#include <algorithm>
#include <string>
#include <array>
#include <cstdint>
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
using WordCode = std::uint32_t;
using Key = std::uint32_t;
static_assert((firstModulus + 1) * firstModulus < UINT32_MAX);
constexpr int maxCodeRadius = 19;

class RowCollision {
public:
    RowCollision(int radius, int partitions, bool prune)
        : radius_(radius), partitions_(partitions), prune_(prune),
          first_(generators<firstModulus>(3)), second_(generators<secondModulus>(5)),
          inverses_(firstModulus) {
        powers_[0] = 1;
        for (int depth = 1; depth <= radius_; ++depth) {
            powers_[depth] = 3 * powers_[depth - 1];
            offsets_[depth] = 2 * powers_[depth - 1] - 1;
        }
        offsets_[radius_ + 1] = 2 * powers_[radius_] - 1;
        inverses_[1] = 1;
        for (std::uint64_t j = 2; j < firstModulus; ++j) {
            inverses_[j] = firstModulus - (firstModulus / j) * inverses_[firstModulus % j] % firstModulus;
            if (inverses_[j] * j % firstModulus != 1) {
                throw std::logic_error("Inverse table verification failed.");
            }
        }
    }

    void run() {
        std::uint64_t expected = offsets_[radius_ + 1];
        if (prune_ && radius_ >= 2) {
            expected -= (powers_[radius_ - 1] - 1) / 2;
        }
        if (prune_ && radius_ >= 3) {
            expected -= (powers_[radius_ - 2] - 1) / 2;
        }
        std::uint64_t visited = 0;
        std::uint64_t firstMatches = 0;
        std::uint64_t bothMatches = 0;
        const auto perPartition = expected / partitions_ + 1;
        records_.reserve(perPartition + perPartition / 64);
        for (int part = 0; part < partitions_; ++part) {
            records_.clear();
            enumerate({0, 0, 1}, -1, 0, 0, part);
            visited += records_.size();
            std::sort(records_.begin(), records_.end());
            const auto counts = collisions();
            firstMatches += counts[0];
            bothMatches += counts[1];
            std::cerr << "partition " << part << ": " << records_.size() << " records, "
                      << counts[0] << " first-modulus pairs, " << counts[1] << " two-modulus pairs\n";
        }
        if (visited != expected) {
            throw std::logic_error("Free-word enumeration count disagrees with the prefix restrictions.");
        }
        std::cerr << "total " << visited << ' ' << firstMatches << ' ' << bothMatches << '\n';
    }

private:
    Key key(const Row& row) const {
        if (row[0] != 0) {
            const auto y = row[1] * inverses_[row[0]] % firstModulus;
            const auto z = row[2] * inverses_[row[0]] % firstModulus;
            return y * firstModulus + z;
        }
        if (row[1] != 0) {
            return firstModulus * firstModulus + row[2] * inverses_[row[1]] % firstModulus;
        }
        return firstModulus * firstModulus + firstModulus;
    }

    void enumerate(const Row& row, int previous, int depth, WordCode rank, int part) {
        const auto slope = key(row);
        if (slope % partitions_ == static_cast<unsigned>(part)) {
            records_.push_back((Packed{slope} << 32) | (offsets_[depth] + rank));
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
            enumerate(multiply<firstModulus>(row, first_[letter]), letter, depth + 1, nextRank, part);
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

    std::array<std::uint64_t, 2> collisions() const {
        std::array<std::uint64_t, 2> result{};
        std::vector<Row> rows;
        for (std::size_t begin = 0; begin < records_.size();) {
            const auto slope = records_[begin] >> 32;
            std::size_t end = begin + 1;
            while (end < records_.size() && records_[end] >> 32 == slope) {
                ++end;
            }
            const auto size = end - begin;
            if (size > 1) {
                result[0] += size * (size - 1) / 2;
                rows.clear();
                for (std::size_t index = begin; index < end; ++index) {
                    rows.push_back(otherRow(WordCode(records_[index])));
                }
                for (std::size_t i = 0; i < size; ++i) {
                    for (std::size_t j = i + 1; j < size; ++j) {
                        if (proportional(rows[i], rows[j])) {
                            ++result[1];
                            print(WordCode(records_[begin + i]));
                            std::cout.put(' ');
                            print(WordCode(records_[begin + j]));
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
    int partitions_;
    bool prune_;
    std::array<Matrix, 4> first_;
    std::array<Matrix, 4> second_;
    std::array<WordCode, maxCodeRadius + 1> powers_{};
    std::array<WordCode, maxCodeRadius + 2> offsets_{};
    std::array<int, maxCodeRadius> path_{};
    std::vector<std::uint64_t> inverses_;
    std::vector<Packed> records_;
};

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc < 3 || argc > 4 || (argc == 4 && std::string(argv[3]) != "full")) {
            throw std::invalid_argument("Supply radius, partition count, and optionally 'full'.");
        }
        const int radius = std::stoi(argv[1]);
        const int partitions = std::stoi(argv[2]);
        if (radius < 0 || radius > maxCodeRadius || partitions < 1) {
            throw std::invalid_argument("Use a radius between 0 and 19 and at least one partition.");
        }
        RowCollision(radius, partitions, argc == 3).run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
