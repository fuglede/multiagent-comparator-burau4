#include <algorithm>
#include <string>
#include <string_view>
#include <array>
#include <condition_variable>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <mutex>
#include <sstream>
#include <stdexcept>
#include <thread>
#include <utility>
#include <vector>

namespace {

constexpr std::uint64_t firstModulus = 65521;
constexpr std::uint64_t secondModulus = 1000000007;
using Row = std::array<std::uint64_t, 3>;
using Matrix = std::array<Row, 3>;

template<std::uint64_t modulus>
std::uint64_t power(std::uint64_t x, std::uint64_t exponent) {
    std::uint64_t result = 1;
    while (exponent != 0) {
        if (exponent % 2 != 0) {
            result = result * x % modulus;
        }
        x = x * x % modulus;
        exponent /= 2;
    }
    return result;
}

template<std::uint64_t modulus>
Row multiply(const Row& row, const Matrix& matrix) {
    Row result{};
    for (int column = 0; column < 3; ++column) {
        result[column] = (row[0] * matrix[0][column] + row[1] * matrix[1][column]
            + row[2] * matrix[2][column]) % modulus;
    }
    return result;
}

template<std::uint64_t modulus>
std::array<Matrix, 4> generators(std::uint64_t t) {
    const auto inverse = power<modulus>(t, modulus - 2);
    if (t * inverse % modulus != 1) {
        throw std::logic_error("Laurent parameter is not a unit.");
    }
    const Matrix s1{{{modulus-t,1,0}, {0,1,0}, {0,0,1}}};
    const Matrix s1Inverse{{{modulus-inverse,inverse,0}, {0,1,0}, {0,0,1}}};
    const Matrix s2{{{1,0,0}, {t,modulus-t,1}, {0,0,1}}};
    const Matrix s2Inverse{{{1,0,0}, {1,modulus-inverse,inverse}, {0,0,1}}};
    const Matrix s3{{{1,0,0}, {0,1,0}, {0,t,modulus-t}}};
    const Matrix s3Inverse{{{1,0,0}, {0,1,0}, {0,1,modulus-inverse}}};
    const auto product = [](const Matrix& left, const Matrix& right) {
        return Matrix{multiply<modulus>(left[0], right), multiply<modulus>(left[1], right),
                      multiply<modulus>(left[2], right)};
    };
    const auto a = product(s3, s1Inverse);
    const auto aInverse = product(s1, s3Inverse);
    const std::array<Matrix, 4> matrices{a, aInverse, product(product(s2, a), s2Inverse),
                                        product(product(s2, aInverse), s2Inverse)};
    for (int letter = 0; letter < 4; ++letter) {
        const Matrix identity{{{1,0,0}, {0,1,0}, {0,0,1}}};
        for (int i = 0; i < 3; ++i) {
            if (multiply<modulus>(matrices[letter][i], matrices[letter ^ 1]) != identity[i]) {
                throw std::logic_error("Folding generator inverse check failed.");
            }
        }
    }
    return matrices;
}

using Packed = std::uint64_t;
using WordCode = std::uint64_t;
using Offset = std::int32_t;
constexpr int maxCodeRadius = 22;
constexpr std::size_t bufferRecords = 32768;
constexpr std::array<Offset, 4> xStep{1, -1, 0, 0};
constexpr std::array<Offset, 4> yStep{0, 0, 1, -1};
constexpr char alphabet[] = "aAbB";

struct Prefix {
    int depth = 0, previous = -1, x = 0, y = 0;
    WordCode rank = 0;

    Prefix extend(int letter) const {
        const auto nextRank = depth == 0 ? letter
            : 3 * rank + (letter - (letter > (previous ^ 1)));
        return {depth + 1, letter, x + xStep[letter], y + yStep[letter], nextRank};
    }
};

struct ExponentBucket {
    int x, y;
    WordCode count;

    // Large groups sort their records in place to cap peak memory.
    bool sortsInPlace() const { return count > 250'000'000; }
    WordCode storageSlots() const { return sortsInPlace() ? count : 2 * count; }
};

// A reversible mix disperses the row and exponent fields across shards.
// Any fingerprint collision only adds a pair to the next exact sieve.
std::uint64_t mix(std::uint64_t value) {
    value = (value ^ (value >> 30)) * 0xbf58476d1ce4e5b9ULL;
    value = (value ^ (value >> 27)) * 0x94d049bb133111ebULL;
    return value ^ (value >> 31);
}

struct Shard {
    std::ofstream file;
    std::vector<Packed> buffer;
    std::uint64_t count = 0;

    void flush() {
        file.write(reinterpret_cast<const char*>(buffer.data()), buffer.size() * sizeof(Packed));
        if (!file) {
            throw std::runtime_error("Writing shard failed.");
        }
        buffer.clear();
    }

    void push(Packed record) {
        buffer.push_back(record);
        ++count;
        if (buffer.size() == bufferRecords) {
            flush();
        }
    }
};

class RowCollision {
public:
    RowCollision(int radius, unsigned shardBits, unsigned groups,
                 std::filesystem::path scratch, bool prune)
        : radius_(radius), shardBits_(shardBits), groups_(groups),
          scratch_(std::move(scratch)), prune_(prune), shards_(1U << shardBits),
          adjusted_(2 * radius + 1), second_(generators<secondModulus>(5)) {
        powers_[0] = 1;
        for (int depth = 1; depth <= radius_; ++depth) {
            powers_[depth] = 3 * powers_[depth - 1];
            offsets_[depth] = 2 * powers_[depth - 1] - 1;
        }
        offsets_[radius_ + 1] = 2 * powers_[radius_] - 1;
        while ((offsets_[radius_ + 1] - 1) >> wordBits_) {
            ++wordBits_;
        }
        const auto first = generators<firstModulus>(3);
        for (int x = -radius_; x <= radius_; ++x) {
            for (int letter = 0; letter < 4; ++letter) {
                // Appending a b-letter of sign yStep adds x*yStep to Heisenberg area.
                const int exponent = 4 * x * yStep[letter] + static_cast<int>(firstModulus - 1);
                const auto scale = power<firstModulus>(3, exponent);
                auto matrix = first[letter];
                for (auto& row : matrix)
                    for (auto& entry : row)
                        entry = entry * scale % firstModulus;
                adjusted_[x + radius_][letter] = matrix;
            }
        }
    }

    void run() {
        if (!std::filesystem::is_directory(scratch_) || !std::filesystem::is_empty(scratch_)) {
            throw std::invalid_argument("Use an existing empty scratch directory for shards.");
        }
        const unsigned perGroup = shards_.size() / groups_;
        std::uint64_t visited = 0;
        std::uint64_t firstMatches = 0;
        std::uint64_t bothMatches = 0;
        for (unsigned group = 0; group < groups_; ++group) {
            shardBegin_ = group * perGroup;
            shardEnd_ = shardBegin_ + perGroup;
            for (unsigned i = shardBegin_; i < shardEnd_; ++i) {
                auto& shard = shards_[i];
                shard.file.open(shardPath(i), std::ios::binary);
                if (!shard.file) {
                    throw std::runtime_error("Opening shard failed.");
                }
                shard.buffer.reserve(bufferRecords);
            }
            enumerate({0, 0, 1}, {});
            std::cerr << "wrote group " << group << '\n';
            for (unsigned i = shardBegin_; i < shardEnd_; ++i) {
                auto& shard = shards_[i];
                shard.flush();
                shard.file.close();
                if (!shard.file) {
                    throw std::runtime_error("Closing shard failed.");
                }
                visited += shard.count;
                const auto counts = checkShard(i);
                firstMatches += counts[0];
                bothMatches += counts[1];
                std::cerr << "shard " << i << ' ' << shard.count << ' ' << counts[0]
                          << ' ' << counts[1] << '\n';
            }
        }
        if (visited != expectedCount()) {
            throw std::logic_error("Enumeration count disagrees with canonical prefix restrictions.");
        }
        std::cerr << "total " << visited << ' ' << firstMatches << ' ' << bothMatches << '\n';
    }

    void runByExponents(unsigned jobs) {
        fillCompletions();
        std::vector<ExponentBucket> buckets;
        for (int x = -radius_; x <= radius_; ++x) {
            for (int y = -radius_; y <= radius_; ++y) {
                if (const auto count = countCompletions({}, x, y)) {
                    buckets.push_back({x, y, count});
                }
            }
        }
        std::sort(buckets.begin(), buckets.end(), [](const auto& a, const auto& b) {
            return a.count > b.count;
        });
        // Account for the auxiliary buffer used by the smaller groups.
        constexpr WordCode storageBudget = 750'000'000;
        for (const auto& bucket : buckets) {
            if (bucket.storageSlots() > storageBudget) {
                throw std::runtime_error("An exponent bucket exceeds the storage budget.");
            }
        }
        std::mutex mutex;
        std::condition_variable room;
        std::size_t next = 0, completed = 0;
        WordCode live = 0, visited = 0;
        std::uint64_t firstMatches = 0, bothMatches = 0;
        std::exception_ptr error;
        auto worker = [&] {
            for (;;) {
                std::unique_lock lock(mutex);
                room.wait(lock, [&] {
                    return error || next == buckets.size()
                        || live + buckets[next].storageSlots() <= storageBudget;
                });
                if (error || next == buckets.size()) {
                    return;
                }
                const auto bucket = buckets[next++];
                live += bucket.storageSlots();
                lock.unlock();
                try {
                    std::ostringstream pairs;
                    const auto counts = checkExponentBucket(bucket, pairs);
                    lock.lock();
                    std::cout << pairs.str() << std::flush;
                    visited += bucket.count;
                    firstMatches += counts[0];
                    bothMatches += counts[1];
                    ++completed;
                    std::cerr << "exponents " << bucket.x << ' ' << bucket.y << ' '
                              << bucket.count << ' ' << counts[0] << ' ' << counts[1]
                              << " progress " << completed << '/' << buckets.size()
                              << ' ' << visited << '\n';
                } catch (...) {
                    if (!lock.owns_lock()) {
                        lock.lock();
                    }
                    error = std::current_exception();
                }
                live -= bucket.storageSlots();
                lock.unlock();
                room.notify_all();
            }
        };
        std::vector<std::thread> workers;
        try {
            for (unsigned i = 0; i < jobs; ++i) {
                workers.emplace_back(worker);
            }
        } catch (...) {
            {
                std::lock_guard lock(mutex);
                error = std::current_exception();
            }
            room.notify_all();
        }
        for (auto& thread : workers) {
            thread.join();
        }
        if (error) {
            std::rethrow_exception(error);
        }
        if (visited != expectedCount() || completed != buckets.size()) {
            throw std::logic_error("The exponent buckets do not cover the canonical words.");
        }
        std::cerr << "total " << visited << ' ' << firstMatches << ' ' << bothMatches << '\n';
    }

private:
    WordCode expectedCount() const {
        auto expected = offsets_[radius_ + 1];
        if (prune_ && radius_ >= 2) {
            expected -= (powers_[radius_ - 1] - 1) / 2;
        }
        if (prune_ && radius_ >= 3) {
            expected -= (powers_[radius_ - 2] - 1) / 2;
        }
        return expected;
    }

    bool allows(const Prefix& prefix, int letter) const {
        if (letter == (prefix.previous ^ 1)) {
            return false;
        }
        return !prune_ || !((prefix.depth == 1 && prefix.previous == 3 && letter == 0)
            || (prefix.depth == 2 && prefix.rank < 3 && prefix.previous == 3 && letter == 1));
    }

    std::filesystem::path shardPath(unsigned i) const {
        return scratch_ / ("area-rows-" + std::to_string(i) + ".bin");
    }

    std::uint64_t digest(const Row& row, int x, int y) const {
        std::uint64_t packed = (std::uint64_t(x + radius_) << 6) | std::uint64_t(y + radius_);
        for (auto entry : row) {
            packed = (packed << 16) | entry;
        }
        return mix(packed);
    }

    void enumerate(const Row& row, const Prefix& prefix) {
        const auto hash = digest(row, prefix.x, prefix.y);
        const unsigned shard = hash >> (64 - shardBits_);
        if (shard >= shardBegin_ && shard < shardEnd_) {
            const auto code = offsets_[prefix.depth] + prefix.rank;
            shards_[shard].push((hash << wordBits_) | code);
        }
        if (prefix.depth == radius_) {
            return;
        }
        for (int letter = 0; letter < 4; ++letter) {
            if (!allows(prefix, letter)) {
                continue;
            }
            enumerate(multiply<firstModulus>(row, adjusted_[prefix.x + radius_][letter]),
                      prefix.extend(letter));
        }
    }

    std::string decode(WordCode code) const {
        const int length = std::upper_bound(offsets_.begin(), offsets_.begin() + radius_ + 2, code)
            - offsets_.begin() - 1;
        std::string word;
        if (length == 0) {
            return word;
        }
        word.reserve(length);
        code -= offsets_[length];
        int previous = code / powers_[length - 1];
        word.push_back(alphabet[previous]);
        code %= powers_[length - 1];
        for (int position = 1; position < length; ++position) {
            const auto place = powers_[length - position - 1];
            const int digit = code / place;
            const int forbidden = previous ^ 1;
            previous = digit + (digit >= forbidden);
            word.push_back(alphabet[previous]);
            code %= place;
        }
        return word;
    }

    std::size_t completionIndex(int remaining, int x, int y) const {
        const int width = 2 * radius_ + 1;
        return ((remaining * width + radius_ + x) * width) + radius_ + y;
    }

    WordCode ways(int remaining, int x, int y, int previous) const {
        if (std::abs(x) + std::abs(y) > remaining) {
            return 0;
        }
        return completions_[completionIndex(remaining, x, y)][previous + 1];
    }

    // Each entry counts suffixes of all lengths up to the remaining budget.
    // The first three letters' coset restrictions are handled separately.
    void fillCompletions() {
        const int width = 2 * radius_ + 1;
        completions_.resize((radius_ + 1) * width * width);
        for (int remaining = 0; remaining <= radius_; ++remaining) {
            for (int x = -remaining; x <= remaining; ++x) {
                const int yBound = remaining - std::abs(x);
                for (int y = -yBound; y <= yBound; ++y) {
                    auto& counts = completions_[completionIndex(remaining, x, y)];
                    for (int previous = -1; previous < 4; ++previous) {
                        auto& count = counts[previous + 1];
                        count = x == 0 && y == 0;
                        for (int letter = 0; remaining && letter < 4; ++letter) {
                            if (letter != (previous ^ 1)) {
                                count += ways(remaining - 1, x - xStep[letter],
                                              y - yStep[letter], letter);
                            }
                        }
                    }
                }
            }
        }
    }

    WordCode countCompletions(const Prefix& prefix, int x, int y) const {
        const int remaining = radius_ - prefix.depth;
        if (!prune_ || prefix.depth >= 3 || remaining == 0) {
            return ways(remaining, x - prefix.x, y - prefix.y, prefix.previous);
        }
        WordCode count = prefix.x == x && prefix.y == y;
        for (int letter = 0; letter < 4; ++letter) {
            if (allows(prefix, letter)) {
                count += countCompletions(prefix.extend(letter), x, y);
            }
        }
        return count;
    }

    std::string decodeInBucket(const ExponentBucket& bucket, WordCode index) const {
        Prefix prefix;
        std::string word;
        word.reserve(radius_);
        for (;;) {
            if (prefix.x == bucket.x && prefix.y == bucket.y) {
                if (index == 0) {
                    return word;
                }
                --index;
            }
            if (prefix.depth == radius_) {
                throw std::logic_error("Index exceeds its exponent bucket.");
            }
            bool found = false;
            for (int letter = 0; letter < 4; ++letter) {
                if (!allows(prefix, letter)) {
                    continue;
                }
                const auto child = prefix.extend(letter);
                const auto count = countCompletions(child, bucket.x, bucket.y);
                if (index < count) {
                    prefix = child;
                    word.push_back(alphabet[letter]);
                    found = true;
                    break;
                }
                index -= count;
            }
            if (!found) {
                throw std::logic_error("Index exceeds its exponent bucket.");
            }
        }
    }

    void enumerateExponents(const Row& row, const Prefix& prefix, const ExponentBucket& target,
                            unsigned bits, std::vector<Packed>& records) const {
        if (prefix.x == target.x && prefix.y == target.y) {
            const auto hash = digest(row, prefix.x, prefix.y);
            records.push_back((hash << bits) | records.size());
        }
        if (prefix.depth == radius_) {
            return;
        }
        for (int letter = 0; letter < 4; ++letter) {
            if (!allows(prefix, letter)) {
                continue;
            }
            const auto child = prefix.extend(letter);
            const int distance = std::abs(child.x - target.x) + std::abs(child.y - target.y);
            if (distance <= radius_ - child.depth) {
                enumerateExponents(multiply<firstModulus>(row, adjusted_[prefix.x + radius_][letter]),
                                   child, target, bits, records);
            }
        }
    }

    Row otherRow(const std::string& word) const {
        Row result{0, 0, 1};
        for (char letter : word) {
            const auto index = std::string_view(alphabet).find(letter);
            result = multiply<secondModulus>(result, second_[index]);
        }
        return result;
    }

    static bool proportional(const Row& left, const Row& right) {
        return left[0] * right[1] % secondModulus == left[1] * right[0] % secondModulus
            && left[0] * right[2] % secondModulus == left[2] * right[0] % secondModulus
            && left[1] * right[2] % secondModulus == left[2] * right[1] % secondModulus;
    }

    static void sortFingerprints(std::vector<Packed>& records, unsigned wordBits) {
        std::vector<Packed> auxiliary(records.size());
        for (unsigned shift = wordBits; shift < 64; shift += 8) {
            std::array<std::size_t, 256> starts{};
            for (auto record : records)
                ++starts[(record >> shift) & 255];
            std::size_t total = 0;
            for (auto& start : starts) {
                const auto count = start;
                start = total;
                total += count;
            }
            for (auto record : records)
                auxiliary[starts[(record >> shift) & 255]++] = record;
            records.swap(auxiliary);
        }
    }

    static void sortFingerprintsInPlace(Packed* begin, Packed* end, unsigned remainingBits) {
        if (end - begin <= 131'072 || remainingBits < 8) {
            std::sort(begin, end);
            return;
        }
        const unsigned shift = remainingBits - 8;
        auto digit = [shift](Packed record) { return (record >> shift) & 255; };
        std::array<std::size_t, 257> offsets{};
        for (auto record = begin; record != end; ++record) {
            ++offsets[digit(*record) + 1];
        }
        for (std::size_t i = 1; i < offsets.size(); ++i) {
            offsets[i] += offsets[i - 1];
        }
        auto next = offsets;
        for (std::size_t bucket = 0; bucket < 256; ++bucket) {
            while (next[bucket] != offsets[bucket + 1]) {
                const auto destination = digit(begin[next[bucket]]);
                if (destination == bucket) {
                    ++next[bucket];
                } else {
                    std::swap(begin[next[bucket]], begin[next[destination]++]);
                }
            }
            sortFingerprintsInPlace(begin + offsets[bucket], begin + offsets[bucket + 1], shift);
        }
    }

    template<class Decode>
    std::array<WordCode, 2> checkRecords(std::vector<Packed>& records, unsigned wordBits,
                                        Decode decodeWord, std::ostream& output,
                                        bool sortInPlace = false) const {
        if (sortInPlace) {
            sortFingerprintsInPlace(records.data(), records.data() + records.size(), 64);
        } else {
            sortFingerprints(records, wordBits);
        }
        const auto wordMask = (Packed{1} << wordBits) - 1;
        std::array<std::uint64_t, 2> result{};
        std::vector<Row> rows;
        std::vector<std::string> words;
        for (std::size_t begin = 0; begin < records.size();) {
            const auto key = records[begin] >> wordBits;
            std::size_t end = begin + 1;
            while (end < records.size() && records[end] >> wordBits == key) {
                ++end;
            }
            const auto size = end - begin;
            if (size > 1) {
                result[0] += size * (size - 1) / 2;
                rows.clear();
                words.clear();
                for (std::size_t i = begin; i < end; ++i) {
                    words.push_back(decodeWord(records[i] & wordMask));
                    rows.push_back(otherRow(words.back()));
                }
                for (std::size_t i = 0; i < size; ++i) {
                    for (std::size_t j = i + 1; j < size; ++j) {
                        if (proportional(rows[i], rows[j])) {
                            ++result[1];
                            output << (words[i].empty() ? "." : words[i]) << ' '
                                   << (words[j].empty() ? "." : words[j]) << '\n';
                        }
                    }
                }
            }
            begin = end;
        }
        return result;
    }

    std::array<WordCode, 2> checkExponentBucket(const ExponentBucket& bucket,
                                               std::ostream& output) const {
        unsigned bits = 0;
        while ((bucket.count - 1) >> bits) {
            ++bits;
        }
        std::vector<Packed> records;
        records.reserve(bucket.count);
        enumerateExponents({0, 0, 1}, {}, bucket, bits, records);
        if (records.size() != bucket.count) {
            throw std::logic_error("Exponent bucket count disagrees with the suffix recurrence.");
        }
        return checkRecords(records, bits, [&](auto index) { return decodeInBucket(bucket, index); },
                            output, bucket.sortsInPlace());
    }

    std::array<WordCode, 2> checkShard(unsigned shard) const {
        const auto path = shardPath(shard);
        std::vector<Packed> records(shards_[shard].count);
        {
            std::ifstream file(path, std::ios::binary);
            file.read(reinterpret_cast<char*>(records.data()), records.size() * sizeof(Packed));
            if (!file || file.peek() != std::char_traits<char>::eof()) {
                throw std::runtime_error("Shard size disagrees with record count.");
            }
        }
        if (!std::filesystem::remove(path)) {
            throw std::runtime_error("Removing processed shard failed.");
        }
        return checkRecords(records, wordBits_, [&](auto code) { return decode(code); }, std::cout);
    }

    int radius_;
    unsigned shardBits_;
    unsigned groups_;
    std::filesystem::path scratch_;
    bool prune_;
    unsigned wordBits_ = 1;
    unsigned shardBegin_ = 0;
    unsigned shardEnd_ = 0;
    std::vector<Shard> shards_;
    std::vector<std::array<Matrix, 4>> adjusted_;
    std::vector<std::array<WordCode, 5>> completions_;
    std::array<Matrix, 4> second_;
    std::array<WordCode, maxCodeRadius + 1> powers_{};
    std::array<WordCode, maxCodeRadius + 2> offsets_{};
};

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc >= 4 && std::string_view(argv[2]) == "exponents") {
            const int radius = std::stoi(argv[1]);
            const int jobs = std::stoi(argv[3]);
            if (radius < 0 || radius > maxCodeRadius || jobs < 1
                    || argc > 5 || (argc == 5 && std::string_view(argv[4]) != "full")) {
                throw std::invalid_argument("Supply radius 0–22, exponents, a positive job count, and optionally 'full'.");
            }
            RowCollision(radius, 1, 1, {}, argc == 4).runByExponents(jobs);
            return 0;
        }
        if (argc < 5 || argc > 6 || (argc == 6 && std::string(argv[5]) != "full")) {
            throw std::invalid_argument("Supply radius, partition settings, and optionally 'full'.");
        }
        const int radius = std::stoi(argv[1]);
        const int bits = std::stoi(argv[2]);
        const int groups = std::stoi(argv[3]);
        if (radius < 0 || radius > maxCodeRadius || bits < 1 || bits > 10 ||
                groups < 1 || groups > (1 << bits) || (1 << bits) % groups != 0) {
            throw std::invalid_argument("Use radius 0–22, 1–10 shard bits and a group count dividing the shards.");
        }
        RowCollision(radius, bits, groups, argv[4], argc == 5).run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
