#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <utility>
#include <vector>

using Integer = std::int64_t;
using Matrix = std::array<Integer, 9>;
using Composition = std::array<int, 7>;

class FieldSweep {
public:
    FieldSweep(Integer modulus, Integer parameter, int order)
        : p(modulus), n(order) {
        if (order < 2 || order > 19 || p < 3 || p > 1000000000 || parameter <= 0 || parameter >= p) {
            throw std::runtime_error("unsupported field parameters");
        }
        for (Integer divisor = 2; divisor * divisor <= p; ++divisor) {
            if (p % divisor == 0) throw std::runtime_error("modulus is composite");
        }
        z_powers.push_back(1);
        for (int i = 1; i < n; ++i) {
            const auto power = reduce(z_powers.back() * parameter);
            if (power == 1) throw std::runtime_error("parameter has smaller order");
            z_powers.push_back(power);
        }
        if (reduce(z_powers.back() * parameter) != 1) {
            throw std::runtime_error("wrong parameter order");
        }
        const Integer inv = z_powers.back();
        const Integer s = reduce(-parameter - inv);
        const Integer middle = reduce(s - 1);
        T = {1, 0, 0, 0, middle, reduce(s * (1 + inv)), 0,
             reduce(1 + parameter), reduce(-middle)};
    }

    std::pair<std::uint64_t, std::uint64_t> run(const Composition& composition, int signs) const {
        std::array<std::vector<Matrix>, 7> turns;
        int sign_index = 0;
        for (int arc = 0; arc < 7; ++arc) {
            std::vector<int> internal;
            for (int j = 0; j < composition[arc]; ++j) {
                internal.push_back((signs & (1 << sign_index)) ? -1 : 1);
                ++sign_index;
            }
            const int outer_choices = arc == 0 ? 1 : n;
            for (int initial = 0; initial < outer_choices; ++initial) {
                Matrix value = multiply(diagonal(initial), T);
                int total = initial;
                for (int power : internal) {
                    value = multiply(multiply(value, diagonal(power)), T);
                    total += power;
                }
                turns[arc].push_back(multiply(multiply(value, diagonal(-total)), swap));
            }
        }
        auto left = products(turns, 0, 4);
        auto right = products(turns, 4, 7);
        for (auto& matrix : right) {
            std::swap(matrix[1], matrix[3]);
            std::swap(matrix[2], matrix[6]);
            std::swap(matrix[5], matrix[7]);
        }
        std::uint64_t survivors = 0;
        for (const auto& first : left) {
            for (const auto& second : right) {
                Integer trace = 0;
                for (int i = 0; i < 9; ++i) trace += first[i] * second[i];
                survivors += trace % p == 1;
            }
        }
        return {static_cast<std::uint64_t>(left.size()) * right.size(), survivors};
    }

private:
    Integer p;
    int n;
    std::vector<Integer> z_powers;
    Matrix T{};
    const Matrix identity{1, 0, 0, 0, 1, 0, 0, 0, 1};
    const Matrix swap{0, 1, 0, 1, 0, 0, 0, 0, 1};

    Integer reduce(Integer value) const {
        const Integer residue = value % p;
        return residue < 0 ? residue + p : residue;
    }

    Matrix diagonal(int exponent) const {
        const int index = (exponent % n + n) % n;
        return {z_powers[(n - index) % n], 0, 0, 0, z_powers[index], 0, 0, 0, 1};
    }

    Matrix multiply(const Matrix& first, const Matrix& second) const {
        Matrix result{};
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                Integer entry = 0;
                for (int k = 0; k < 3; ++k) entry += first[3*i+k] * second[3*k+j];
                result[3*i+j] = entry % p;
            }
        }
        return result;
    }

    std::vector<Matrix> products(const std::array<std::vector<Matrix>, 7>& turns,
                                 int first, int last) const {
        std::vector<Matrix> level{identity};
        for (int i = first; i < last; ++i) {
            std::vector<Matrix> next;
            next.reserve(level.size() * turns[i].size());
            for (const auto& before : level) {
                for (const auto& turn : turns[i]) next.push_back(multiply(before, turn));
            }
            level = std::move(next);
        }
        return level;
    }
};

bool canonical(const Composition& composition) {
    auto rotate = composition;
    for (int i = 1; i < 7; ++i) {
        std::rotate(rotate.begin(), rotate.begin() + 1, rotate.end());
        if (rotate < composition) return false;
    }
    return true;
}

void compositions(int position, int remaining, Composition& composition,
                  std::vector<Composition>& output) {
    if (position == 6) {
        composition[position] = remaining;
        if (canonical(composition)) output.push_back(composition);
        return;
    }
    for (int value = 0; value <= remaining; ++value) {
        composition[position] = value;
        compositions(position + 1, remaining - value, composition, output);
    }
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const FieldSweep search(std::atoll(argv[1]), std::atoll(argv[2]), std::atoi(argv[3]));
    Composition composition{};
    std::vector<Composition> cases;
    compositions(0, 3, composition, cases);
    if (cases.size() != 12) throw std::runtime_error("incorrect rotation quotient");
    std::uint64_t words = 0;
    std::uint64_t survivors = 0;
    int profiles = 0;
    for (const auto& sequence : cases) {
        for (int signs = 0; signs < 8; ++signs) {
            const auto [tested, survived] = search.run(sequence, signs);
            for (const auto count : sequence) std::printf("%d", count);
            std::printf(" %d %llu %llu\n", signs, (unsigned long long)tested,
                        (unsigned long long)survived);
            ++profiles;
            words += tested;
            survivors += survived;
        }
    }
    std::printf("Total %d profiles, %llu phase choices, %llu survivors\n",
                profiles, (unsigned long long)words, (unsigned long long)survivors);
}
