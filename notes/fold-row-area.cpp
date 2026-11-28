#include <algorithm>
#include <string>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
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
constexpr int maxCodeRadius = 20;
constexpr std::size_t bufferRecords = 32768;
constexpr std::array<Offset, 4> xStep{1, -1, 0, 0};
constexpr std::array<Offset, 4> yStep{0, 0, 1, -1};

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
        wordMask_ = (Packed{1} << wordBits_) - 1;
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
        std::uint64_t expected = offsets_[radius_ + 1];
        if (prune_ && radius_ >= 2) {
            expected -= (powers_[radius_ - 1] - 1) / 2;
        }
        if (prune_ && radius_ >= 3) {
            expected -= (powers_[radius_ - 2] - 1) / 2;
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
            enumerate({0, 0, 1}, -1, 0, 0, 0, 0);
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
        if (visited != expected) {
            throw std::logic_error("Enumeration count disagrees with canonical prefix restrictions.");
        }
        std::cerr << "total " << visited << ' ' << firstMatches << ' ' << bothMatches << '\n';
    }

private:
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

    void enumerate(const Row& row, int previous, int depth, WordCode rank, int x, int y) {
        const auto hash = digest(row, x, y);
        const unsigned shard = hash >> (64 - shardBits_);
        if (shard >= shardBegin_ && shard < shardEnd_) {
            const auto code = offsets_[depth] + rank;
            shards_[shard].push((hash << wordBits_) | code);
        }
        if (depth == radius_) {
            return;
        }
        const int forbidden = previous ^ 1;
        for (int letter = 0; letter < 4; ++letter) {
            if (letter == forbidden) {
                continue;
            }
            if (prune_ && ((depth == 1 && previous == 3 && letter == 0)
                    || (depth == 2 && path_[0] == 0 && previous == 3 && letter == 1))) {
                continue;
            }
            path_[depth] = letter;
            const WordCode nextRank = depth == 0 ? letter : 3 * rank + (letter - (letter > forbidden));
            enumerate(multiply<firstModulus>(row, adjusted_[x + radius_][letter]),
                      letter, depth + 1, nextRank, x + xStep[letter], y + yStep[letter]);
        }
    }

    std::array<int, maxCodeRadius> decode(WordCode code, int& length) const {
        length = std::upper_bound(offsets_.begin(), offsets_.begin() + radius_ + 2, code)
            - offsets_.begin() - 1;
        std::array<int, maxCodeRadius> word{};
        if (length == 0) {
            return word;
        }
        code -= offsets_[length];
        word[0] = code / powers_[length - 1];
        code %= powers_[length - 1];
        for (int position = 1; position < length; ++position) {
            const auto place = powers_[length - position - 1];
            const int digit = code / place;
            const int forbidden = word[position - 1] ^ 1;
            word[position] = digit + (digit >= forbidden);
            code %= place;
        }
        return word;
    }

    Row otherRow(WordCode code) const {
        int length;
        const auto word = decode(code, length);
        Row result{0, 0, 1};
        for (int position = 0; position < length; ++position) {
            result = multiply<secondModulus>(result, second_[word[position]]);
        }
        return result;
    }

    void print(WordCode code) const {
        int length;
        const auto word = decode(code, length);
        if (!length) {
            std::cout.put('.');
        }
        for (int position = 0; position < length; ++position) {
            std::cout.put("aAbB"[word[position]]);
        }
    }

    static bool proportional(const Row& left, const Row& right) {
        return left[0] * right[1] % secondModulus == left[1] * right[0] % secondModulus
            && left[0] * right[2] % secondModulus == left[2] * right[0] % secondModulus
            && left[1] * right[2] % secondModulus == left[2] * right[1] % secondModulus;
    }

    void sortFingerprints(std::vector<Packed>& records) const {
        std::vector<Packed> auxiliary(records.size());
        for (unsigned shift = wordBits_; shift < 64; shift += 8) {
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

    std::array<std::uint64_t, 2> checkShard(unsigned shard) const {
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
        sortFingerprints(records);
        std::array<std::uint64_t, 2> result{};
        std::vector<Row> rows;
        for (std::size_t begin = 0; begin < records.size();) {
            const auto key = records[begin] >> wordBits_;
            std::size_t end = begin + 1;
            while (end < records.size() && records[end] >> wordBits_ == key) {
                ++end;
            }
            const auto size = end - begin;
            if (size > 1) {
                result[0] += size * (size - 1) / 2;
                rows.clear();
                for (std::size_t i = begin; i < end; ++i)
                    rows.push_back(otherRow(records[i] & wordMask_));
                for (std::size_t i = 0; i < size; ++i) {
                    for (std::size_t j = i + 1; j < size; ++j) {
                        if (proportional(rows[i], rows[j])) {
                            ++result[1];
                            print(records[begin + i] & wordMask_);
                            std::cout.put(' ');
                            print(records[begin + j] & wordMask_);
                            std::cout.put('\n');
                        }
                    }
                }
            }
            begin = end;
        }
        return result;
    }

    int radius_;
    unsigned shardBits_;
    unsigned groups_;
    std::filesystem::path scratch_;
    bool prune_;
    unsigned wordBits_ = 1;
    Packed wordMask_ = 1;
    unsigned shardBegin_ = 0;
    unsigned shardEnd_ = 0;
    std::vector<Shard> shards_;
    std::vector<std::array<Matrix, 4>> adjusted_;
    std::array<Matrix, 4> second_;
    std::array<WordCode, maxCodeRadius + 1> powers_{};
    std::array<WordCode, maxCodeRadius + 2> offsets_{};
    std::array<int, maxCodeRadius> path_{};
};

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc < 5 || argc > 6 || (argc == 6 && std::string(argv[5]) != "full")) {
            throw std::invalid_argument("Supply radius, shard bits, groups, scratch directory, and optionally 'full'.");
        }
        const int radius = std::stoi(argv[1]);
        const int bits = std::stoi(argv[2]);
        const int groups = std::stoi(argv[3]);
        if (radius < 0 || radius > maxCodeRadius || bits < 1 || bits > 10 ||
                groups < 1 || groups > (1 << bits) || (1 << bits) % groups != 0) {
            throw std::invalid_argument("Use radius 0–20, 1–10 shard bits and a group count dividing the shards.");
        }
        RowCollision(radius, bits, groups, argv[4], argc == 5).run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
