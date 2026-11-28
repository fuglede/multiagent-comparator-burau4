#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

using Coefficient = __int128_t;
using Monomial = uint32_t;
using Poly = std::unordered_map<Monomial, Coefficient>;
using Ranks = std::array<int, 6>;
using Matrix = std::array<std::array<Poly, 3>, 3>;

void add_term(Poly& output, Monomial monomial, Coefficient coefficient) {
    auto& value = output[monomial];
    if (__builtin_add_overflow(value, coefficient, &value)) std::abort();
    if (value == 0) output.erase(monomial);
}

Coefficient multiplied(Coefficient left, Coefficient right) {
    Coefficient result;
    if (__builtin_mul_overflow(left, right, &result)) std::abort();
    return result;
}

Poly plus(Poly a, const Poly& b, Coefficient sign = 1) {
    for (auto [m, c] : b) add_term(a, m, multiplied(sign, c));
    return a;
}

Poly times(const Poly& a, const Poly& b) {
    Poly output;
    for (auto [m, c] : a)
        for (auto [n, d] : b) add_term(output, m + n, multiplied(c, d));
    return output;
}

Matrix pair_forms(int i, int j, const std::array<Poly, 6>& positions) {
    Poly weight = {{0, (i + j) % 2 ? -1 : 1}};
    for (int k = 0; k < 6; ++k) {
        if (k == i || k == j) continue;
        for (int l = k + 1; l < 6; ++l) {
            if (l == i || l == j) continue;
            weight = times(weight, plus(positions[l], positions[k], -1));
        }
    }
    const Poly sum = plus(positions[i], positions[j]);
    const Poly product = times(positions[i], positions[j]);
    Poly mixed = times(sum, sum);
    mixed = plus(mixed, mixed);
    mixed = plus(std::move(mixed), product, -11);
    Matrix forms;
    const std::array<Poly, 3> moments{{{{0, 1}}, sum, mixed}};
    const std::array<Poly, 3> numerator{{{{0, 1}}, sum, product}};
    for (int r = 0; r < 3; ++r) {
        auto scaled = times(weight, moments[r]);
        for (int s = 0; s < 3; ++s) forms[r][s] = times(scaled, numerator[s]);
    }
    return forms;
}

Poly determinant(const Matrix& entries) {
    Poly result;
    for (int j = 0; j < 3; ++j) {
        int a = (j + 1) % 3, b = (j + 2) % 3;
        auto minor = plus(times(entries[1][a], entries[2][b]),
                          times(entries[1][b], entries[2][a]), -1);
        result = plus(std::move(result), times(entries[0][j], minor));
    }
    return result;
}

Poly quadratic_resultant(const std::array<Poly, 3>& left, const std::array<Poly, 3>& right) {
    const Poly a = plus(times(left[0], right[2]), times(left[2], right[0]), -1);
    const Poly b = plus(times(left[0], right[1]), times(left[1], right[0]), -1);
    const Poly c = plus(times(left[1], right[2]), times(left[2], right[1]), -1);
    return plus(times(a, a), times(b, c), -1);
}

Monomial leading(const Poly& poly) {
    return std::max_element(poly.begin(), poly.end(), [](auto a, auto b) {
        return a.first < b.first;
    })->first;
}

std::optional<Poly> divide(const Poly& numerator, const Poly& divisor) {
    auto lead = leading(divisor);
    auto coefficient = divisor.at(lead);
    std::map<Monomial,Coefficient> remainder(numerator.begin(), numerator.end());
    Poly result;
    while (!remainder.empty()) {
        auto [monomial, value] = *remainder.rbegin();
        for (int i = 0; i < 5; ++i)
            if ((monomial >> (5*i) & 31) < (lead >> (5*i) & 31)) return {};
        if (value % coefficient) return {};
        auto quotient_monomial = monomial - lead;
        auto quotient_value = value / coefficient;
        add_term(result, quotient_monomial, quotient_value);
        for (auto [m, c] : divisor) {
            const auto key = m + quotient_monomial;
            auto& coefficient = remainder[key];
            const auto adjustment = multiplied(-c, quotient_value);
            if (__builtin_add_overflow(coefficient, adjustment, &coefficient)) std::abort();
            if (coefficient == 0) remainder.erase(key);
        }
    }
    return result;
}

bool divisible(Monomial left, Monomial right) {
    for (int i = 0; i < 5; ++i) {
        if ((left >> (5*i) & 31) < (right >> (5*i) & 31)) return false;
    }
    return true;
}

Poly remainder(Poly poly, const Poly& divisor) {
    const auto factor = leading(divisor);
    const auto coefficient = divisor.at(factor);
    while (true) {
        bool found = false;
        Monomial monomial = 0;
        for (auto [m,c] : poly) {
            if ((!found || m > monomial) && divisible(m, factor)) {
                found = true;
                monomial = m;
            }
        }
        if (!found) return poly;
        const auto value = poly.at(monomial);
        const auto adjust = value % coefficient == 0 ? 1 : (coefficient < 0 ? -coefficient : coefficient);
        const auto scale = value % coefficient == 0 ? value / coefficient : (coefficient < 0 ? -value : value);
        if (adjust != 1) {
            for (auto& [m,c] : poly) c = multiplied(c, adjust);
        }
        for (auto [m,c] : divisor) add_term(poly, m + monomial - factor, multiplied(-c, scale));
    }
}

Poly permute(const Poly& poly, const std::array<int,5>& order) {
    Poly result;
    for (auto [m,c] : poly) {
        Monomial transformed = 0;
        for (int i=0;i<5;++i) transformed |= (m >> (5*i)&31) << (5*order[i]);
        result.emplace(transformed,c);
    }
    return result;
}

bool definite(const Poly& poly) {
  return !poly.empty() && (std::all_of(poly.begin(),poly.end(),[](auto a){return a.second>0;}) ||
    std::all_of(poly.begin(),poly.end(),[](auto a){return a.second<0;}));
}

Ranks canonical(Ranks ranks) {
    Ranks reversed = ranks;
    std::reverse(reversed.begin() + 1, reversed.end());
    Ranks reflected = ranks;
    for (int& rank : reflected) rank = 5 - rank;
    std::rotate(reflected.begin(), std::find(reflected.begin(), reflected.end(), 0), reflected.end());
    Ranks reflected_reversed = reflected;
    std::reverse(reflected_reversed.begin() + 1, reflected_reversed.end());
    return std::min({ranks, reversed, reflected, reflected_reversed});
}


Poly strip(Poly poly, const std::vector<Poly>& differences) {
    for (const auto& difference : differences) {
        while (!poly.empty()) {
            auto quotient = divide(poly, difference);
            if (!quotient) break;
            poly = std::move(*quotient);
        }
    }
    return poly;
}

void check_last_rank(const Poly& mixed) {
    const Poly a{{1U << 0, 1}}, b{{1U << 5, 1}}, c{{1U << 10, 1}},
               d{{1U << 15, 1}}, e{{1U << 20, 1}};
    const Poly left = times(times(b, plus(c, e, -2)), plus(b, c));
    const Poly right = times(times(e, plus(d, b, -1)), plus(plus(d, b, -1), e));
    assert(mixed == plus(left, right));
}

bool excludes_gamma_six(const Ranks& ranks, const Matrix& rows, const std::vector<Poly>& differences) {
    // With constant numerator the third row plus nine W12 gives twice W03.
    std::array<Poly, 4> tests{
        rows[0][0], rows[1][0], plus(rows[2][0], rows[0][2], 9), rows[0][2]
    };
    for (auto& test : tests) test = strip(std::move(test), differences);
    if (ranks == Ranks{0, 1, 3, 5, 4, 2}) check_last_rank(tests[3]);
    if (std::any_of(tests.begin(), tests.end(), definite)) return true;

    // Pseudo-remainders preserve a necessary zero, since both inputs vanish.
    if (ranks == Ranks{0, 1, 4, 5, 3, 2}) {
        const std::array<int, 5> order{0, 1, 4, 2, 3};
        bool result = definite(remainder(permute(tests[1], order), permute(tests[3], order)));
        assert(result);
        return result;
    }
    if (ranks == Ranks{0, 1, 5, 2, 4, 3}) {
        bool result = definite(remainder(tests[0], tests[3]));
        assert(result);
        return result;
    }
    if (ranks == Ranks{0, 3, 2, 4, 1, 5}) {
        bool result = definite(remainder(tests[2], tests[3]));
        assert(result);
        return result;
    }
    return false;
}

std::vector<std::pair<Ranks, Ranks>> compatible_pairs(const std::vector<Ranks>& canonical_ranks) {
    std::vector<std::pair<Ranks, Ranks>> result;
    for (const auto& p : canonical_ranks) {
        Ranks q{0, 1, 2, 3, 4, 5};
        do {
            Ranks shifted = q;
            std::rotate(shifted.begin(), std::find(shifted.begin(), shifted.end(), 0), shifted.end());
            if (std::find(canonical_ranks.begin(), canonical_ranks.end(), canonical(shifted))
                == canonical_ranks.end()) continue;
            bool matches = true;
            // Normalize the y weights positive at rank zero. The sign of the
            // x weight at vertical rank zero then fixes its parity pattern.
            int zero = std::find(q.begin(), q.end(), 0) - q.begin();
            int x_sign = p[zero] > p[(zero + 5) % 6] ? 1 : -1;
            for (int i = 0; i < 6; ++i) {
                int dx = p[i] > p[(i + 5) % 6] ? 1 : -1;
                int dy = q[(i + 1) % 6] > q[i] ? 1 : -1;
                int expected_x = q[i] % 2 ? -x_sign : x_sign;
                int expected_y = p[i] % 2 ? -1 : 1;
                if (dx != expected_x || dy != expected_y) {
                    matches = false;
                    break;
                }
            }
            if (matches) result.emplace_back(p, q);
        } while (std::next_permutation(q.begin(), q.end()));
    }
    return result;
}

void emit_determinant(const Ranks& ranks, const Poly& reduced) {
    assert(!reduced.empty());
    for (int rank : ranks) std::cout << rank;
    std::cout << ' ' << reduced.size() << '\n';
    const std::map<Monomial, Coefficient> sorted(reduced.begin(), reduced.end());
    for (auto [monomial, coefficient] : sorted) {
        assert(coefficient > std::numeric_limits<int64_t>::min());
        assert(coefficient <= std::numeric_limits<int64_t>::max());
        std::cout << static_cast<int64_t>(coefficient);
        for (int i = 0; i < 5; ++i) std::cout << ' ' << (monomial >> (5*i) & 31);
        std::cout << '\n';
    }
}

int main(int argc, char** argv) {
    const bool emit = argc == 2 && std::string_view(argv[1]) == "--emit-determinants";
    assert(argc == 1 || emit);
    std::array<Poly, 6> positions{};
    for (int i = 0; i < 5; ++i) {
        positions[i+1] = positions[i];
        add_term(positions[i+1], 1 << (5*i), 1);
    }
    std::array<std::array<Matrix, 6>, 6> forms;
    std::vector<Poly> differences;
    for (int i = 0; i < 6; ++i) {
        for (int j = i + 1; j < 6; ++j) {
            forms[i][j] = pair_forms(i, j, positions);
            differences.push_back(plus(positions[j], positions[i], -1));
        }
    }
    Ranks ranks{0,1,2,3,4,5};
    int canonical_count = 0, determinant_count = 0, resultant_count = 0;
    std::vector<Ranks> gamma_six_candidates;
    do {
        if (ranks != canonical(ranks)) continue;
        ++canonical_count;
        Matrix rows;
        for (int i = 0; i < 6; ++i) {
            for (int j = i + 1; j < 6; ++j) {
                auto [x, y] = std::minmax(ranks[i], ranks[j]);
                int sign = ranks[i] < ranks[j] ? 1 : -1;
                for (int r = 0; r < 3; ++r) {
                    for (int s = 0; s < 3; ++s) {
                        rows[r][s] = plus(std::move(rows[r][s]), forms[x][y][r][s], sign);
                    }
                }
            }
        }
        auto det = strip(determinant(rows), differences);
        if (emit) {
            emit_determinant(ranks, det);
            continue;
        }
        const bool gamma_six_excluded = excludes_gamma_six(ranks, rows, differences);
        int positive = 0, negative = 0;
        for (auto [m,c] : det) {
            positive += c > 0;
            negative += c < 0;
        }
        bool excludes = (positive > 0 && negative == 0) || (negative > 0 && positive == 0);
        if (ranks == Ranks{0, 3, 2, 5, 1, 4}) {
            // Replace b(8a² - 14ae + 14e²) and d(14a² - 14ae + 8e²)
            // by their positive square decompositions.
            const Monomial a = 1, b = 1 << 5, d = 1 << 15, e = 1 << 20;
            add_term(det, 2*a + b, -8);
            add_term(det, a + b + e, 14);
            add_term(det, b + 2*e, -14);
            add_term(det, 2*a + d, -14);
            add_term(det, a + d + e, 14);
            add_term(det, d + 2*e, -8);
            excludes = std::all_of(det.begin(), det.end(), [](auto term) {
                return term.second > 0;
            });
        }
        const char* reason = nullptr;
        if (excludes) {
            ++determinant_count;
            reason = "determinant";
        } else {
            for (auto& row : rows) {
                for (const auto& difference : differences) {
                    while (true) {
                        if (std::all_of(row.begin(), row.end(), [](const Poly& p) { return p.empty(); })) break;
                        auto d0 = divide(row[0], difference);
                        if (!d0) break;
                        auto d1 = divide(row[1], difference);
                        if (!d1) break;
                        auto d2 = divide(row[2], difference);
                        if (!d2) break;
                        row = {std::move(*d0), std::move(*d1), std::move(*d2)};
                    }
                }
            }
            auto resultant = strip(quadratic_resultant(rows[0], rows[1]), differences);
            const bool positive_resultant = std::all_of(resultant.begin(), resultant.end(),
                [](auto term) { return term.second > 0; });
            const bool negative_resultant = std::all_of(resultant.begin(), resultant.end(),
                [](auto term) { return term.second < 0; });
            if (!resultant.empty() && (positive_resultant || negative_resultant)) {
                ++resultant_count;
                reason = "resultant";
            }
        }
        if (reason) {
            for (int r : ranks) std::cout << r;
            std::cout << ' ' << reason << '\n';
        }
        if (!reason && !gamma_six_excluded) gamma_six_candidates.push_back(ranks);
    } while (std::next_permutation(ranks.begin() + 1, ranks.end()));
    assert(canonical_count == 38);
    if (emit) return 0;
    assert(determinant_count == 10 && resultant_count == 4);
    const std::vector<std::pair<Ranks, Ranks>> expected{
        {{0, 1, 3, 5, 4, 2}, {4, 5, 3, 1, 0, 2}},
    };
    auto pairs = compatible_pairs(gamma_six_candidates);
    assert(pairs == expected);
    std::cout << "Unique gamma-six rank pair: 013542 / 453102\n";
}
