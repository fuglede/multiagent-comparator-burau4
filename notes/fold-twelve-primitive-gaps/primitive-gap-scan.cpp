#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#include <limits>
#include <numeric>


using Integer = int64_t;
using Ranks = std::array<int, 6>;
using GapProfile = std::array<int, 5>;
using RankTerm = std::pair<GapProfile, Integer>;
using Cubic = std::array<Integer, 4>;

std::vector<RankTerm> read_cubic(int size, int limit) {
    assert(size > 0 && size <= 35);
    std::vector<RankTerm> terms(size);
    __int128_t coefficient_bound = 0;
    for (auto& [exponents, coefficient] : terms) {
        std::cin >> coefficient;
        for (int& exponent : exponents) {
            std::cin >> exponent;
            assert(0 <= exponent && exponent <= 3);
        }
        assert(std::cin.good());
        assert(std::accumulate(exponents.begin(), exponents.end(), 0) == 3);
        assert(coefficient > std::numeric_limits<Integer>::min());
        coefficient_bound += coefficient > 0 ? coefficient : -coefficient;
    }
    // Every partial sum and Horner intermediate stays within this bound.
    assert(coefficient_bound * limit * limit * limit <= std::numeric_limits<Integer>::max());
    return terms;
}

Cubic powers(int value) {
    const Integer square = Integer(value) * value;
    return {1, value, square, square * value};
}

Integer evaluate(const Cubic& coefficients, int x) {
    return ((coefficients[3] * x + coefficients[2]) * x + coefficients[1]) * x + coefficients[0];
}

constexpr Integer modulus = 1000000007;

Integer residue(Integer value) {
    value %= modulus;
    return value < 0 ? value + modulus : value;
}

bool passes_binary_quadratics(const Ranks& rank, const GapProfile& gaps) {
    std::array<Integer, 6> heights{};
    std::partial_sum(gaps.begin(), gaps.end(), heights.begin() + 1);
    std::array<std::array<Integer, 3>, 3> rows{};
    for (int first = 0; first < 6; ++first) {
        for (int second = first + 1; second < 6; ++second) {
            const auto [i, j] = std::minmax(rank[first], rank[second]);
            Integer weight = (i + j) % 2 ? -1 : 1;
            if (rank[first] > rank[second]) weight = -weight;
            for (int k = 0; k < 6; ++k) {
                if (k == i || k == j) continue;
                for (int l = k + 1; l < 6; ++l) {
                    if (l == i || l == j) continue;
                    weight = residue(weight * (heights[l] - heights[k]));
                }
            }
            const Integer sum = heights[i] + heights[j];
            const Integer product = heights[i] * heights[j];
            const std::array<Integer, 3> moment{1, sum, 2*sum*sum - 11*product};
            const std::array<Integer, 3> numerator{1, sum, product};
            for (int row = 0; row < 3; ++row) {
                Integer scaled = residue(weight * moment[row]);
                for (int column = 0; column < 3; ++column) {
                    rows[row][column] = residue(rows[row][column] + scaled * numerator[column]);
                }
            }
        }
    }
    for (int row = 0; row < 3; ++row) {
        const auto& left = rows[row];
        const auto& right = rows[(row + 1) % 3];
        Integer a = residue(left[1]*right[2] - left[2]*right[1]);
        Integer b = residue(left[2]*right[0] - left[0]*right[2]);
        Integer c = residue(left[0]*right[1] - left[1]*right[0]);
        if (residue(b*b - a*c) != 0) return false;
    }
    return true;
}

void scan_rank(const Ranks& rank, const std::vector<RankTerm>& terms, int span_limit, int gap_limit) {
    uint64_t tested = 0, zero = 0, passed = 0;
    for (int a = 1; a <= gap_limit && a + 4 <= span_limit; ++a) {
        auto a_power = powers(a);
        for (int b = 1; b <= gap_limit && a + b + 3 <= span_limit; ++b) {
            auto b_power = powers(b);
            for (int c = 1; c <= gap_limit && a + b + c + 2 <= span_limit; ++c) {
                auto c_power = powers(c);
                std::array<Cubic, 4> in_d_and_e{};
                for (const auto& [exponents, coefficient] : terms) {
                    auto [i, j, k, l, m] = exponents;
                    in_d_and_e[m][l] += coefficient * a_power[i] * b_power[j] * c_power[k];
                }
                for (int d = 1; d <= gap_limit && a + b + c + d + 1 <= span_limit; ++d) {
                    Cubic in_e;
                    for (int i = 0; i < 4; ++i) in_e[i] = evaluate(in_d_and_e[i], d);
                    int end = std::min(gap_limit, span_limit - a - b - c - d);
                    const int prefix_gcd = std::gcd(std::gcd(a, b), std::gcd(c, d));
                    tested += end;
                    for (int e = 1; e <= end; ++e) {
                        if (evaluate(in_e, e) != 0) continue;
                        if (std::gcd(prefix_gcd, e) != 1) continue;
                        ++zero;
                        if (!passes_binary_quadratics(rank, {a, b, c, d, e})) continue;
                        ++passed;
                        for (int index : rank) std::cout << index;
                        std::cout << ' ' << a << ' ' << b << ' ' << c << ' ' << d << ' ' << e << '\n';
                    }
                }
            }
        }
    }
    for (int index : rank) std::cerr << index;
    std::cerr << ' ' << tested << ' ' << zero << ' ' << passed << '\n';
}

int main(int argc, char** argv) {
    assert(argc == 3);
    const int span_limit = std::stoi(argv[1]);
    const int gap_limit = std::stoi(argv[2]);
    assert(span_limit >= 5 && span_limit <= 1000);
    assert(gap_limit >= 1 && gap_limit <= span_limit);
    std::string rank_label;
    int size, count = 0;
    while (std::cin >> rank_label >> size) {
        assert(rank_label.size() == 6);
        Ranks rank;
        for (int i = 0; i < 6; ++i) rank[i] = rank_label[i] - '0';
        Ranks sorted = rank;
        std::sort(sorted.begin(), sorted.end());
        assert((sorted == Ranks{0, 1, 2, 3, 4, 5}));
        scan_rank(rank, read_cubic(size, gap_limit), span_limit, gap_limit);
        ++count;
    }
    assert(std::cin.eof() && count == 38);
}
