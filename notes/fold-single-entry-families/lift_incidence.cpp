#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using Number = std::int64_t;
using Row = std::array<Number, 3>;
using Modes = std::array<Row, 2>;
using Form = std::array<Number, 4>;
constexpr Number p = 65537;
constexpr Number q = 998244353;

struct Family {
    Modes first;
    Modes second;
    int suffix_length = 0;
    int suffix_last = 0;
    int blocked_extension = 0;
};

struct Match {
    std::uint32_t left;
    std::uint32_t right;
};
static_assert(sizeof(Match) == 2 * sizeof(std::uint32_t));

template<Number Modulus>
Number dot(const Row& left, const Row& right) {
    return (left[0]*right[0] + left[1]*right[1] + left[2]*right[2]) % Modulus;
}

template<Number Modulus>
Form pairing(const Modes& left, const Modes& right) {
    return {dot<Modulus>(left[0], right[0]), dot<Modulus>(left[0], right[1]),
            dot<Modulus>(left[1], right[0]), dot<Modulus>(left[1], right[1])};
}

Number exponentiate(Number base, Number exponent, Number modulus) {
    Number result = 1;
    while (exponent) {
        if (exponent % 2) {
            result = result * base % modulus;
        }
        base = base * base % modulus;
        exponent /= 2;
    }
    return result;
}

struct Sieve {
    std::array<Number, 16> first{};
    std::array<Number, 32> second{};
    std::array<Number, p> inverse{};
    std::array<int, p> phase{};

    Sieve() {
        phase.fill(-1);
        inverse[1] = 1;
        for (Number n = 2; n < p; ++n) {
            inverse[n] = p - (p/n) * inverse[p%n] % p;
        }
        for (int i = 0; i < 16; ++i) {
            first[i] = exponentiate(2, 6*i, p);
            phase[first[i]] = i;
        }
        const auto root = exponentiate(3, (q-1)/64, q);
        for (int i = 0; i < 32; ++i) {
            second[i] = exponentiate(root, 6*i, q);
        }
    }

    bool lifts(const Form& form, int m, int n) const {
        for (int j : {m, m+16}) {
            auto origin = (form[0]+form[2]*second[j]) % q;
            auto direction = (form[1]+form[3]*second[j]) % q;
            if (n < 0) {
                if (direction == 0) {
                    if (origin == 0) {
                        return true;
                    }
                    continue;
                }
                for (auto beta : second) {
                    if ((origin+direction*beta) % q == 0) {
                        return true;
                    }
                }
            } else if ((origin+direction*second[n]) % q == 0 ||
                       (origin+direction*second[n+16]) % q == 0) {
                return true;
            }
        }
        return false;
    }

    bool accepts(const Family& left, const Family& right) const {
        const auto form = pairing<p>(left.first, right.first);
        Form higher{};
        bool prepared = false;
        for (int m = 0; m < 16; ++m) {
            auto origin = (form[0]+form[2]*first[m]) % p;
            auto direction = (form[1]+form[3]*first[m]) % p;
            int n = -1;
            if (direction) {
                n = phase[(p-origin)*inverse[direction] % p];
                if (n < 0) {
                    continue;
                }
            } else if (origin) {
                continue;
            }
            if (!prepared) {
                higher = pairing<q>(left.second, right.second);
                prepared = true;
            }
            if (lifts(higher, m, n)) {
                return true;
            }
        }
        return false;
    }
};

bool canonical_split(const Family& row, const Family& column, int radius) {
    if (row.suffix_length && column.suffix_length && row.suffix_last == column.suffix_last) {
        return false;
    }
    return row.suffix_length == 0 || column.suffix_length == radius ||
           column.blocked_extension == -row.suffix_last;
}

bool read_families(std::vector<Family>& families, bool canonical) {
    for (auto& family : families) {
        if (canonical && !(std::cin >> family.suffix_length >> family.suffix_last >> family.blocked_extension)) {
            return false;
        }
        for (auto* modes : {&family.first, &family.second}) {
            for (auto& row : *modes) {
                for (auto& value : row) {
                    if (!(std::cin >> value)) {
                        return false;
                    }
                }
            }
        }
    }
    return true;
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const Sieve sieve;
    const bool canonical = argc == 2 && std::string_view(argv[1]) == "--canonical-splits";
    if (argc > 1 && !canonical) {
        return 1;
    }
    std::uint32_t row_count, column_count;
    std::vector<Match> matches;
    while (std::cin >> row_count >> column_count) {
        std::vector<Family> rows(row_count), columns(column_count);
        int radius = 0;
        if (canonical && !(std::cin >> radius)) {
            return 1;
        }
        if (!read_families(rows, canonical) || !read_families(columns, canonical)) {
            return 1;
        }
        matches.clear();
        for (std::uint32_t i = 0; i < row_count; ++i) {
            for (std::uint32_t j = 0; j < column_count; ++j) {
                if ((!canonical || canonical_split(rows[i], columns[j], radius)) &&
                    sieve.accepts(rows[i], columns[j])) {
                    matches.push_back({i, j});
                }
            }
        }
        auto size = matches.size();
        std::cout.write(reinterpret_cast<const char*>(&size), sizeof(size));
        std::cout.write(reinterpret_cast<const char*>(matches.data()), size * sizeof(Match));
        std::cout.flush();
    }
}
