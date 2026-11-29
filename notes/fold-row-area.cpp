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
constexpr int maxCodeRadius = 24;
constexpr std::size_t bufferRecords = 32768;
constexpr std::array<Offset, 4> xStep{1, -1, 0, 0};
constexpr std::array<Offset, 4> yStep{0, 0, 1, -1};
constexpr char alphabet[] = "aAbB";

constexpr int moment_modulus = 4;
constexpr int moment_keys = moment_modulus*moment_modulus;
using MomentCounts = std::array<WordCode, moment_keys>;

int translate_moments(int key, int x, int y) {
    const int a = static_cast<unsigned>(key / moment_modulus+x) % moment_modulus;
    const int b = static_cast<unsigned>(key % moment_modulus+y) % moment_modulus;
    return a*moment_modulus+b;
}

std::pair<int, int> moment_step(int x, int y, int letter) {
    return {x*(x-1)/2*yStep[letter], y*(y+1)/2*xStep[letter]};
}

struct Prefix {
    int depth = 0, previous = -1, x = 0, y = 0;
    WordCode rank = 0;
    int moment = 0;

    Prefix extend(int letter) const {
        const auto nextRank = depth == 0 ? letter
            : 3 * rank + (letter - (letter > (previous ^ 1)));
        const auto [dx, dy] = moment_step(x, y, letter);
        return {depth+1, letter, x+xStep[letter], y+yStep[letter], nextRank,
                translate_moments(moment, dx, dy)};
    }
};

class MomentSuffixes {
public:
    MomentSuffixes(int radius, int target_x, int target_y)
        : radius_(radius), width_(2*radius+1),
          totals_(std::size_t(radius+1)*width_*width_*5) {
        for (int remaining = 0; remaining <= radius_; ++remaining) {
            const int depth = radius_-remaining;
            for (int x = -depth; x <= depth; ++x) {
                const int yBound = depth-std::abs(x);
                for (int y = -yBound; y <= yBound; ++y) {
                    if (std::abs(target_x-x)+std::abs(target_y-y) > remaining) {
                        continue;
                    }
                    for (int previous = -1; previous < 4; ++previous) {
                        auto& current = totals_[index(remaining, x, y, previous)];
                        current[0] = x == target_x && y == target_y;
                        for (int letter = 0; remaining > 0 && letter < 4; ++letter) {
                            if (letter == (previous ^ 1)) {
                                continue;
                            }
                            const auto [dx,dy] = moment_step(x, y, letter);
                            const auto& children = totals_[index(remaining-1, x+xStep[letter],
                                                                 y+yStep[letter], letter)];
                            for (int m = 0; m < moment_keys; ++m) {
                                current[translate_moments(m, dx, dy)] += children[m];
                            }
                        }
                    }
                }
            }
        }
    }

    WordCode count(const Prefix& prefix, int target) const {
        const auto rest = translate_moments(target, -(prefix.moment / moment_modulus),
                                           -(prefix.moment % moment_modulus));
        return totals_[index(radius_-prefix.depth, prefix.x, prefix.y, prefix.previous)][rest];
    }

private:
    std::size_t index(int length, int x, int y, int previous) const {
        return ((std::size_t(length)*width_+radius_+x)*width_+radius_+y)*5+previous+1;
    }

    int radius_, width_;
    std::vector<MomentCounts> totals_;
};

bool sorts_in_place(WordCode count) { return count > 250'000'000; }

struct ExponentBucket {
    int x, y;
    WordCode count;
    const MomentCounts* refinements = nullptr;
    int moment = 0;

    bool accepts(const Prefix& prefix, const MomentSuffixes* suffixes) const {
        return x == prefix.x && y == prefix.y && (suffixes == nullptr || moment == prefix.moment);
    }

    WordCode storageSlots() const {
        const auto slots = [](WordCode size) { return sorts_in_place(size) ? size : 2*size; };
        if (refinements == nullptr) {
            return slots(count);
        }
        WordCode largest = 0;
        for (const auto part : *refinements) {
            largest = std::max(largest, slots(part));
        }
        return largest;
    }
};

#ifndef FOLD_ROW_MOMENT_THRESHOLD
#define FOLD_ROW_MOMENT_THRESHOLD 750000000
#endif
constexpr WordCode moment_threshold = FOLD_ROW_MOMENT_THRESHOLD;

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

    void runByExponents(unsigned jobs, bool refine) {
        fillCompletions();
        const auto distribution = refine ? momentDistribution() : std::vector<MomentCounts>{};
        std::vector<ExponentBucket> buckets;
        for (int x = -radius_; x <= radius_; ++x) {
            for (int y = -radius_; y <= radius_; ++y) {
                if (const auto count = countCompletions({}, x, y)) {
                    const auto* parts = refine && count > moment_threshold
                        ? &distribution[planeIndex(x, y)] : nullptr;
                    if (parts != nullptr) {
                        WordCode divided = 0;
                        for (const auto part : *parts) {
                            divided += part;
                        }
                        if (divided != count) {
                            throw std::logic_error("Moment groups disagree with the signed exponent count.");
                        }
                    }
                    buckets.push_back({x, y, count, parts});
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

    std::size_t planeIndex(int x, int y) const {
        const int width = 2*radius_+1;
        return std::size_t(x+radius_)*width+y+radius_;
    }

    std::vector<MomentCounts> momentDistribution() const {
        const int width = 2*radius_+1;
        std::vector<MomentCounts> totals(width*width);
        using Layer = std::vector<std::array<MomentCounts, 4>>;
        Layer frontier(totals.size()), next(totals.size());
        const int start_depth = std::min(radius_, 3);
        const auto seed = [&](const auto& self, const Prefix& prefix) -> void {
            const auto index = planeIndex(prefix.x, prefix.y);
            ++totals[index][prefix.moment];
            if (prefix.depth == start_depth) {
                if (prefix.previous >= 0) {
                    ++frontier[index][prefix.previous][prefix.moment];
                }
                return;
            }
            for (int letter = 0; letter < 4; ++letter) {
                if (allows(prefix, letter)) {
                    self(self, prefix.extend(letter));
                }
            }
        };
        seed(seed, {});
        for (int depth = start_depth; depth < radius_; ++depth) {
            std::fill(next.begin(), next.end(), Layer::value_type{});
            for (int x = -depth; x <= depth; ++x) {
                const int yBound = depth-std::abs(x);
                for (int y = -yBound; y <= yBound; ++y) {
                    const auto& current = frontier[planeIndex(x, y)];
                    for (int letter = 0; letter < 4; ++letter) {
                        const auto target = planeIndex(x+xStep[letter], y+yStep[letter]);
                        const auto [dx,dy] = moment_step(x, y, letter);
                        for (int m = 0; m < moment_keys; ++m) {
                            WordCode amount = 0;
                            for (int previous = 0; previous < 4; ++previous) {
                                if (previous != (letter ^ 1)) {
                                    amount += current[previous][m];
                                }
                            }
                            const int key = translate_moments(m, dx, dy);
                            next[target][letter][key] += amount;
                            totals[target][key] += amount;
                        }
                    }
                }
            }
            frontier.swap(next);
        }
        return totals;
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

    WordCode countBucketCompletions(const Prefix& prefix, const ExponentBucket& bucket,
                                    const MomentSuffixes* suffixes) const {
        if (suffixes == nullptr) {
            return countCompletions(prefix, bucket.x, bucket.y);
        }
        if (!prune_ || prefix.depth >= 3 || prefix.depth == radius_) {
            return suffixes->count(prefix, bucket.moment);
        }
        WordCode count = bucket.accepts(prefix, suffixes);
        for (int letter = 0; letter < 4; ++letter) {
            if (allows(prefix, letter)) {
                count += countBucketCompletions(prefix.extend(letter), bucket, suffixes);
            }
        }
        return count;
    }

    std::string decodeInBucket(const ExponentBucket& bucket, const MomentSuffixes* suffixes,
                               WordCode index) const {
        Prefix prefix;
        std::string word;
        word.reserve(radius_);
        for (;;) {
            if (bucket.accepts(prefix, suffixes)) {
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
                const auto count = countBucketCompletions(child, bucket, suffixes);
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
                            const MomentSuffixes* suffixes, unsigned bits,
                            std::vector<Packed>& records) const {
        if (target.accepts(prefix, suffixes)) {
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
            const int distance = std::abs(child.x-target.x)+std::abs(child.y-target.y);
            if (distance <= radius_-child.depth && (suffixes == nullptr ||
                    countBucketCompletions(child, target, suffixes) != 0)) {
                enumerateExponents(multiply<firstModulus>(row, adjusted_[prefix.x+radius_][letter]),
                                   child, target, suffixes, bits, records);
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

    std::array<WordCode, 2> checkRowGroup(const ExponentBucket& bucket,
                                         const MomentSuffixes* suffixes, std::ostream& output) const {
        unsigned bits = 0;
        while ((bucket.count - 1) >> bits) {
            ++bits;
        }
        std::vector<Packed> records;
        records.reserve(bucket.count);
        enumerateExponents({0, 0, 1}, {}, bucket, suffixes, bits, records);
        if (records.size() != bucket.count) {
            throw std::logic_error("Exponent bucket count disagrees with the suffix recurrence.");
        }
        return checkRecords(records, bits,
            [&](auto index) { return decodeInBucket(bucket, suffixes, index); },
            output, sorts_in_place(bucket.count));
    }

    std::array<WordCode, 2> checkExponentBucket(const ExponentBucket& bucket,
                                               std::ostream& output) const {
        if (bucket.refinements == nullptr) {
            return checkRowGroup(bucket, nullptr, output);
        }
        MomentSuffixes suffixes(radius_, bucket.x, bucket.y);
        std::array<WordCode, 2> totals{};
        for (int moment = 0; moment < moment_keys; ++moment) {
            const auto count = (*bucket.refinements)[moment];
            const ExponentBucket group{bucket.x, bucket.y, count, nullptr, moment};
            if (count != countBucketCompletions({}, group, &suffixes)) {
                throw std::logic_error("The two moment group counts disagree.");
            }
            if (count != 0) {
                const auto results = checkRowGroup(group, &suffixes, output);
                totals[0] += results[0];
                totals[1] += results[1];
            }
        }
        return totals;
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
        const auto mode = argc >= 3 ? std::string_view(argv[2]) : std::string_view{};
        if (argc >= 4 && (mode == "exponents" || mode == "moments")) {
            const int radius = std::stoi(argv[1]);
            const int jobs = std::stoi(argv[3]);
            if (radius < 0 || radius > maxCodeRadius || jobs < 1
                    || argc > 5 || (argc == 5 && std::string_view(argv[4]) != "full")) {
                throw std::invalid_argument("Supply radius 0–24, exponents or moments, a positive job count, and optionally 'full'.");
            }
            RowCollision(radius, 1, 1, {}, argc == 4).runByExponents(jobs, mode == "moments");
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
            throw std::invalid_argument("Use radius 0–24, 1–10 shard bits and a group count dividing the shards.");
        }
        RowCollision(radius, bits, groups, argv[4], argc == 5).run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
