#include <string>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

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

constexpr int maxRadius = 22;
constexpr std::array<char, 4> names{'a', 'A', 'b', 'B'};

class Sweep {
public:
    explicit Sweep(int radius)
        : radius_(radius), first_(generators<firstModulus>(3)), second_(generators<secondModulus>(5)) {}

    void run() {
        visit({firstModulus - 4, 1, 0}, -1, 0);
        std::uint64_t expected = 1;
        std::uint64_t width = 2;
        for (int length = 1; length <= radius_; ++length) {
            expected += width;
            width *= 3;
        }
        if (visited_ != expected || checked_ != (expected + 1) / 2 + radius_ % 2) {
            throw std::logic_error("Incorrect freely reduced enumeration count.");
        }
        std::cerr << "total " << visited_ << ' ' << checked_ << ' '
                  << firstHits_[0] << ' ' << firstHits_[1] << ' '
                  << secondHits_[0] << ' ' << secondHits_[1] << '\n';
    }

private:
    void pairings(const Row& row, int depth) {
        ++checked_;
        if (row[0] != 0 && row[2] != 0) {
            return;
        }
        Row other{secondModulus - 6, 1, 0};
        for (int i = 0; i < depth; ++i) {
            other = multiply<secondModulus>(other, second_[word_[i]]);
        }
        for (int column : {0, 2}) {
            if (row[column] != 0) {
                continue;
            }
            ++firstHits_[column / 2];
            if (other[column] == 0) {
                ++secondHits_[column / 2];
                std::cout << (column + 1) << ' ';
                if (depth == 0)
                    std::cout << '.';
                for (int i = 0; i < depth; ++i)
                    std::cout << names[word_[i]];
                std::cout << '\n';
            }
        }
    }

    void visit(const Row& row, int previous, int depth) {
        ++visited_;
        if (depth == 0 || previous >= 2) {
            pairings(row, depth);
        }
        if (depth == radius_) {
            return;
        }
        for (int letter = (depth == 0 ? 2 : 0); letter < 4; ++letter) {
            if (letter == (previous ^ 1)) {
                continue;
            }
            word_[depth] = letter;
            visit(multiply<firstModulus>(row, first_[letter]), letter, depth + 1);
        }
    }

    int radius_;
    std::array<Matrix, 4> first_;
    std::array<Matrix, 4> second_;
    std::array<int, maxRadius> word_{};
    std::uint64_t visited_ = 0;
    std::uint64_t checked_ = 0;
    std::array<std::uint64_t, 2> firstHits_{};
    std::array<std::uint64_t, 2> secondHits_{};
};

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 2) {
            throw std::invalid_argument("Supply a folding radius.");
        }
        const int radius = std::stoi(argv[1]);
        if (radius < 0 || radius > maxRadius) {
            throw std::invalid_argument("Use a radius from 0 through 22.");
        }
        Sweep(radius).run();
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << '\n';
        return 1;
    }
}
