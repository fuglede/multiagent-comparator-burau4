#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {

constexpr std::uint64_t prime = 1000000007;
constexpr int maxRadius = 30;
using Row = std::array<std::uint64_t, 3>;
using Matrix = std::array<Row, 3>;

Row multiply(const Row& row, const Matrix& matrix) {
    Row result{};
    for (int column = 0; column < 3; ++column) {
        result[column] = (row[0] * matrix[0][column] + row[1] * matrix[1][column]
            + row[2] * matrix[2][column]) % prime;
    }
    return result;
}

Matrix multiply(const Matrix& left, const Matrix& right) {
    return {multiply(left[0], right), multiply(left[1], right), multiply(left[2], right)};
}

template<bool quotient>
class Search {
public:
    Search(const std::array<Matrix, 4>& matrices, int radius)
        : matrices_(matrices), radius_(radius) {}

    void run() {
        enumerate(quotient ? Row{1, 0, 0} : Row{0, 0, 1}, -1, 0);
        std::uint64_t expected = 1;
        for (int depth = 0; depth <= radius_; ++depth) {
            if (visited_[depth] != expected) {
                throw std::logic_error("Reduced-word enumeration count is wrong.");
            }
            std::cerr << depth << ' ' << visited_[depth] << ' ' << zeros_[depth] << '\n';
            expected = depth == 0 ? (quotient ? 2 : 4) : expected * 3;
        }
    }

private:
    void enumerate(const Row& row, int previous, int depth) {
        ++visited_[depth];
        if (row[quotient ? 2 : 0] == 0) {
            ++zeros_[depth];
            if (depth == 0) {
                std::cout.put('.');
            } else {
                if constexpr (quotient) {
                    for (int index = depth; index > 0; --index) {
                        std::cout.put(word_[index - 1]);
                    }
                } else {
                    std::cout.write(word_.data(), depth);
                }
            }
            std::cout.put('\n');
        }
        if (depth == radius_) {
            return;
        }
        for (int letter = quotient && depth == 0 ? 2 : 0; letter < 4; ++letter) {
            if ((letter ^ 1) == previous) {
                continue;
            }
            word_[depth] = "aAbB"[letter];
            enumerate(multiply(row, matrices_[letter]), letter, depth + 1);
        }
    }

    const std::array<Matrix, 4>& matrices_;
    int radius_;
    std::array<char, maxRadius> word_{};
    std::array<std::uint64_t, maxRadius + 1> visited_{};
    std::array<std::uint64_t, maxRadius + 1> zeros_{};
};

}  // namespace

int main(int argc, char** argv) {
    try {
        const int radius = argc >= 2 ? std::stoi(argv[1]) : 17;
        const bool quotient = argc == 3 && std::string(argv[2]) == "quotient";
        if (argc > 3 || radius < 0 || radius > maxRadius || (argc == 3 && !quotient)) {
            throw std::invalid_argument("Provide radius 0–30 and optionally 'quotient'.");
        }
        const std::uint64_t t = quotient ? 3 : 2;
        const std::uint64_t u = (prime + 1) / t;
        const std::uint64_t u2 = (u * u) % prime;
        if ((t * u) % prime != 1) {
            throw std::logic_error("Chosen Laurent parameter inverse check failed.");
        }
        const Matrix identity{{{1,0,0}, {0,1,0}, {0,0,1}}};
        const Matrix s1{{{prime-t,1,0}, {0,1,0}, {0,0,1}}};
        const Matrix s1Inverse{{{prime-u,u,0}, {0,1,0}, {0,0,1}}};
        const Matrix s2{{{1,0,0}, {t,prime-t,1}, {0,0,1}}};
        const Matrix s2Inverse{{{1,0,0}, {1,prime-u,u}, {0,0,1}}};
        const Matrix s3{{{1,0,0}, {0,1,0}, {0,t,prime-t}}};
        const Matrix s3Inverse{{{1,0,0}, {0,1,0}, {0,1,prime-u}}};
        const auto a = multiply(s3, s1Inverse);
        const auto aInverse = multiply(s1, s3Inverse);
        const auto b = multiply(multiply(s2, a), s2Inverse);
        const auto bInverse = multiply(multiply(s2, aInverse), s2Inverse);
        if (a != Matrix{{{prime-u,u,0}, {0,1,0}, {0,t,prime-t}}}
            || b != Matrix{{{0,prime-u2,u2}, {0,prime-u,u-t}, {t,prime-1,prime+1-t}}}) {
            throw std::logic_error("Folding matrices disagree with Statement/Fold.lean.");
        }
        const std::array<Matrix, 4> matrices{a,aInverse,b,bInverse};
        for (int letter = 0; letter < 4; ++letter) {
            if (multiply(matrices[letter], matrices[letter ^ 1]) != identity) {
                throw std::logic_error("Folding generator inverse check failed.");
            }
        }
        if (quotient) {
            auto transposed = matrices;
            for (auto& element : transposed) {
                for (int row = 0; row < 3; ++row) {
                    for (int col = row + 1; col < 3; ++col) {
                        std::swap(element[row][col], element[col][row]);
                    }
                }
            }
            Search<true>(transposed, radius).run();
        } else {
            Search<false>(matrices, radius).run();
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
