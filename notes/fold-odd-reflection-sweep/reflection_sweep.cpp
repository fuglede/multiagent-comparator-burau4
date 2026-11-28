#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {

constexpr std::uint32_t default_prime = 998244353;
constexpr std::uint32_t mersenne_prime = 2147483647;
constexpr int maximum_length = 63;
using Residue = std::uint32_t;
using Matrix = std::array<Residue, 9>;

template<Residue prime>
Residue power(Residue value, std::uint32_t exponent) {
    std::uint64_t result = 1;
    while (exponent != 0) {
        if ((exponent & 1) != 0) {
            result = result * value % prime;
        }
        value = std::uint64_t(value) * value % prime;
        exponent >>= 1;
    }
    return result;
}

template<Residue prime>
struct Sweep {
    explicit Sweep(Residue parameter, int radius)
        : t(parameter), u(power<prime>(t, prime - 2)), s((t + u) % prime),
          p((s + prime - 1) % prime), q((prime + 1 - t) % prime),
          sqb(std::uint64_t(s) * ((prime + 1 - u) % prime) % prime),
          max_depth(radius) {}

    Matrix product(const Matrix& left, int generator) const {
        Matrix right{};
        for (int row = 0; row < 9; row += 3) {
            const auto x = left[row];
            const auto y = left[row + 1];
            const auto z = left[row + 2];
            if (generator == 0) {
                right[row] = y;
                right[row + 1] = x;
                right[row + 2] = z;
            } else if (generator == 1) {
                right[row] = std::uint64_t(y) * (prime - t) % prime;
                right[row + 1] = std::uint64_t(x) * (prime - u) % prime;
                right[row + 2] = z;
            } else {
                right[row] = x;
                right[row + 1] = (std::uint64_t(p) * y + std::uint64_t(q) * z) % prime;
                right[row + 2] = (std::uint64_t(sqb) * y + std::uint64_t(prime - p) * z) % prime;
            }
        }
        return right;
    }

    void recurse(const Matrix& left, int length, int last) {
        if ((length & 1) != 0 && length >= 3 && last != 0) {
            ++tested[length];
            if ((std::uint64_t(left[0]) + left[4] + left[8]) % prime == 1) {
                ++survived[length];
                std::cout << "candidate ";
                std::cout.write(word.data(), length);
                std::cout << '\n';
            }
        }
        if (length == max_depth) {
            return;
        }
        for (int generator = 0; generator != 3; ++generator) {
            if (generator == last || (length + 1 == max_depth && generator == 0)) {
                continue;
            }
            word[length] = char('0' + generator);
            recurse(product(left, generator), length + 1, generator);
        }
    }

    void run(const std::string& prefix) {
        Matrix start{1, 0, 0, 0, 1, 0, 0, 0, 1};
        int last = -1;
        if (prefix.empty() || prefix.front() != '0' || prefix.size() >= std::size_t(max_depth)) {
            throw std::runtime_error("prefix must begin with 0 and be shorter than the maximum length");
        }
        for (std::size_t i = 0; i != prefix.size(); ++i) {
            const int generator = prefix[i] - '0';
            if (generator < 0 || generator > 2 || generator == last) {
                throw std::runtime_error("prefix must be reduced in 0, 1, and 2");
            }
            start = product(start, generator);
            word[i] = prefix[i];
            last = generator;
        }
        recurse(start, int(prefix.size()), last);
        for (int i = 3; i <= max_depth; i += 2) {
            std::cout << "length " << i << " tested " << tested[i]
                      << " survived " << survived[i] << '\n';
        }
    }

    Residue trace_after(const Matrix& left, int generator) const {
        if (generator == 1) {
            return (std::uint64_t(left[1]) * (prime - t) +
                    std::uint64_t(left[3]) * (prime - u) + left[8]) % prime;
        }
        return (std::uint64_t(p) * left[4] + std::uint64_t(q) * left[5] +
                std::uint64_t(sqb) * left[7] + std::uint64_t(prime - p) * left[8] +
                left[0]) % prime;
    }

    // Generate lexicographically least rotations of binary turn words.
    // A zero turn adds one to the current color and a one turn subtracts one.
    void necklaces(const Matrix& left, int position, int period, int color, int ones,
                   const std::string& prefix) {
        const auto inherited = turns[position - period];
        for (int bit = inherited; bit <= 1; ++bit) {
            if (std::size_t(position) <= prefix.size() && bit != prefix[position - 1] - '0') {
                continue;
            }
            const int new_ones = ones + bit;
            if (new_ones > max_depth / 2) {
                continue;
            }
            const int period_after = bit == inherited ? period : position;
            const int next = (color + 1 + bit) % 3;
            turns[position] = bit;
            if (position + 1 == max_depth) {
                // The last turn must return to color zero.
                if (next == 0) {
                    continue;
                }
                const int closing_bit = 2 - next;
                const int closing_inherited = turns[max_depth - period_after];
                if (closing_bit < closing_inherited || new_ones + closing_bit > max_depth / 2) {
                    continue;
                }
                const int closing_period = closing_bit == closing_inherited ? period_after : max_depth;
                if (max_depth % closing_period != 0) {
                    continue;
                }
                ++tested[max_depth];
                if (trace_after(left, next) == 1) {
                    ++survived[max_depth];
                    word[position] = char('0' + next);
                    std::cout << "candidate ";
                    std::cout.write(word.data(), max_depth);
                    std::cout << '\n';
                }
                continue;
            }
            word[position] = char('0' + next);
            necklaces(product(left, next), position + 1, period_after, next, new_ones, prefix);
        }
    }

    void run_necklaces(const std::string& prefix) {
        if (prefix.size() >= std::size_t(max_depth) || prefix.find_first_not_of("01") != std::string::npos) {
            throw std::runtime_error("turn prefix must be binary and shorter than the length");
        }
        const Matrix identity{1, 0, 0, 0, 1, 0, 0, 0, 1};
        word[0] = '0';
        necklaces(product(identity, 0), 1, 1, 0, 0, prefix);
        std::cout << "necklace length " << max_depth << " tested " << tested[max_depth]
                  << " survived " << survived[max_depth] << '\n';
    }

    Residue t, u, s, p, q, sqb;
    int max_depth;
    std::array<char, maximum_length + 1> word{};
    std::array<int, maximum_length + 1> turns{};
    std::array<std::uint64_t, maximum_length + 1> tested{}, survived{};
};

template<Residue prime>
void sweep(int argc, char** argv) {
    if (argc < 3 || argc > 5) {
        throw std::runtime_error("usage: reflection_sweep parameter maximum-odd-length [prefix | --necklaces [turn-prefix]] [--prime31]");
    }
    const auto parameter = std::stoull(argv[1]);
    const auto radius = std::stoi(argv[2]);
    if (parameter == 0 || parameter >= prime || radius < 3 || radius > maximum_length || radius % 2 == 0) {
        throw std::runtime_error("require a nonzero residue and an odd length from 3 to " +
                                 std::to_string(maximum_length));
    }
    const std::string mode = argc >= 4 ? argv[3] : "0";
    if (mode == "--necklaces") {
        Sweep<prime>(parameter, radius).run_necklaces(argc == 5 ? argv[4] : "");
    } else {
        if (argc == 5) {
            throw std::runtime_error("a fifth argument requires --necklaces");
        }
        Sweep<prime>(parameter, radius).run(mode);
    }
}

}  // namespace

int main(int argc, char** argv) {
    if (argc > 1 && std::string(argv[argc-1]) == "--prime31") {
        sweep<mersenne_prime>(argc-1, argv);
    } else {
        sweep<default_prime>(argc, argv);
    }
}
