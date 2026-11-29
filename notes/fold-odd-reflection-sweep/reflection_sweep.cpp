#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <limits>
#include <mutex>
#include <sstream>
#include <thread>
#include <utility>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

constexpr std::uint32_t default_prime = 998244353;
constexpr std::uint32_t mersenne_prime = 2147483647;
constexpr int maximum_length = 63;
constexpr int suffix_depth = 10;
constexpr unsigned suffix_count = 1u << suffix_depth;
using Suffix = std::uint16_t;
using Residue = std::uint32_t;
using Matrix = std::array<Residue, 9>;

#ifndef REFLECTION_GAUSSIAN_JOIN
#define REFLECTION_GAUSSIAN_JOIN 0
#endif
constexpr bool gaussian_join = REFLECTION_GAUSSIAN_JOIN != 0;

int positive_mod3(int n) {
    const int residue = n % 3;
    return residue < 0 ? residue + 3 : residue;
}

struct HeightResidues {
    using Totals = std::array<std::int8_t, 3>;
    Totals vertical{}, sum{}, difference{}, horizontal{};

    static int paired(const Totals& totals, int end, int start) {
        const int fixed_sum = positive_mod3(end);
        const int r = fixed_sum == 0 ? 1 : 0;
        const int s = fixed_sum == 0 ? 2 : fixed_sum;
        return totals[positive_mod3(r - start)] - totals[positive_mod3(s - start)];
    }

    void append_horizontal(int x, int y, int sign) {
        const int right = x - (sign < 0);
        vertical[positive_mod3(y)] += sign;
        sum[positive_mod3(y + right)] += sign;
        difference[positive_mod3(y - right)] += sign;
    }

    HeightResidues followed_by(const HeightResidues& tail, int x, int y) const {
        HeightResidues result = *this;
        for (int r = 0; r < 3; ++r) {
            result.vertical[positive_mod3(r+y)] += tail.vertical[r];
            result.sum[positive_mod3(r+x+y)] += tail.sum[r];
            result.difference[positive_mod3(r+y-x)] += tail.difference[r];
            result.horizontal[positive_mod3(r+x)] += tail.horizontal[r];
        }
        return result;
    }

    bool other_directions_zero(const HeightResidues& tail, int x, int y, int end_x, int end_y) const {
        return paired(sum, end_y + end_x - 1, 0)
                + paired(tail.sum, end_y + end_x - 1, y + x) == 0
            && paired(difference, end_y - end_x + 1, 0)
                + paired(tail.difference, end_y - end_x + 1, y - x) == 0
            && paired(horizontal, end_x, 0) + paired(tail.horizontal, end_x, x) == 0;
    }
};

struct UnitJet {
    std::array<std::int8_t, 3> pair_sums{};
    // Area of the two pair sums other than the indicated one.
    std::array<std::int16_t, 3> areas{};
    std::uint8_t parity = 0;

    int pair_sign(int omitted) const {
        return __builtin_parity(parity & (7u ^ (1u << omitted))) ? -1 : 1;
    }

    void append(int color) {
        if (color == 1) {
            const int step = pair_sign(2);
            areas[0] += pair_sums[1] * step;
            areas[1] += pair_sums[0] * step;
            pair_sums[2] += step;
        } else if (color == 2) {
            const int step0 = pair_sign(0);
            const int step1 = pair_sign(1);
            areas[0] -= pair_sums[2] * step1;
            areas[1] -= pair_sums[2] * step0;
            areas[2] += pair_sums[0] * step1 - pair_sums[1] * step0;
            pair_sums[0] += step0;
            pair_sums[1] += step1;
        }
        parity ^= 1u << color;
    }

    int opposite_suffix(int omitted) const {
        return -pair_sign(omitted) * pair_sums[omitted];
    }

    int combined_area(const UnitJet& tail, int omitted) const {
        const int a = omitted == 0 ? 1 : 0;
        const int b = omitted == 2 ? 1 : 2;
        const int sign_a = pair_sign(a);
        const int sign_b = pair_sign(b);
        return areas[omitted] + sign_a * sign_b * tail.areas[omitted]
            + pair_sums[a] * sign_b * tail.pair_sums[b]
            - pair_sums[b] * sign_a * tail.pair_sums[a];
    }

    bool area_zero_with(const UnitJet& tail, int omitted) const {
        return combined_area(tail, omitted) == 0;
    }

    UnitJet followed_by(const UnitJet& tail) const {
        UnitJet result = *this;
        for (int i = 0; i < 3; ++i) {
            result.areas[i] = combined_area(tail, i);
            result.pair_sums[i] += pair_sign(i)*tail.pair_sums[i];
        }
        result.parity ^= tail.parity;
        return result;
    }

    bool zero_with(const UnitJet& tail) const {
        const unsigned odd = parity ^ tail.parity;
        if (odd == 0 || (odd & (odd - 1))) {
            return false;
        }
        const int omitted = __builtin_ctz(odd);
        return tail.pair_sums[omitted] == opposite_suffix(omitted)
            && area_zero_with(tail, omitted);
    }
};

struct GaussianInteger {
    int real = 0;
    int imaginary = 0;

    GaussianInteger rotate(unsigned quarter_turns) const {
        switch (quarter_turns & 3) {
        case 0: return *this;
        case 1: return {-imaginary, real};
        case 2: return {-real, -imaginary};
        default: return {imaginary, -real};
        }
    }

    GaussianInteger operator+(const GaussianInteger& other) const {
        return {real + other.real, imaginary + other.imaginary};
    }

    bool is_zero() const { return real == 0 && imaginary == 0; }

    int modulo_two() const { return (real & 1) | ((imaginary & 1) << 1); }
};

struct FourthRoot {
    using Translation = std::array<GaussianInteger, 2>;
    // Row i of the monomial linear part is i^phase[i] in column i^swap.
    Translation translation{};
    std::array<unsigned, 2> phase{};
    unsigned swap = 0;

    void append(int color) {
        if (color == 0) {
            std::swap(translation[0], translation[1]);
            swap ^= 1;
        } else if (color == 1) {
            const auto first = translation[0].rotate(1);
            translation[0] = translation[1].rotate(3);
            translation[1] = first;
            phase[swap] = (phase[swap] + 1) & 3;
            phase[swap ^ 1] = (phase[swap ^ 1] + 3) & 3;
            swap ^= 1;
        } else {
            translation[1] = translation[1].rotate(2) + GaussianInteger{1, 0};
            phase[swap ^ 1] = (phase[swap ^ 1] + 2) & 3;
        }
    }

    FourthRoot followed_by(const FourthRoot& tail) const {
        FourthRoot result;
        result.swap = swap ^ tail.swap;
        for (unsigned i = 0; i < 2; ++i) {
            result.phase[i] = (phase[i] + tail.phase[i ^ swap]) & 3;
            const auto col = i ^ tail.swap;
            result.translation[col] = translation[i].rotate(tail.phase[i]) + tail.translation[col];
        }
        return result;
    }

    Translation pullback() const {
        return {translation[swap].rotate(0u-phase[0]),
                translation[swap ^ 1].rotate(0u-phase[1])};
    }

    bool involutive() const {
        for (unsigned i = 0; i < 2; ++i) {
            if (((phase[i] + phase[i ^ swap]) & 3) != 0
                    || !(translation[i].rotate(phase[i]) + translation[i ^ swap]).is_zero()) {
                return false;
            }
        }
        return true;
    }

    static int join_key(const Translation& row, int final_height, int odd_color) {
        if (final_height % 2 != 0) {
            const unsigned axis = (static_cast<unsigned>(final_height) & 3) == 1;
            return row[axis].modulo_two();
        }
        return (row[0] + row[1].rotate(odd_color == 1 ? 1 : 0)).modulo_two();
    }
};

std::int64_t shifted_cubic(int displacement, int exponent, int first, int second, int cubic) {
    const std::int64_t d = displacement;
    return 8 * cubic + 12 * d * second + 6 * d * d * first + d * d * d * exponent;
}

struct HeightMoments {
    int height = 0;
    int exponent = 0;
    int first = 0;
    int second = 0;
    int cubic = 0;
    UnitJet unit_jet;
    HeightResidues residues;
    FourthRoot fourth_root;

    void append(int color, int index) {
        unit_jet.append(color);
        if constexpr (gaussian_join) {
            fourth_root.append(color);
        }
        const int sign = (index & 1) == 0 ? 1 : -1;
        if (color == 1) {
            residues.append_horizontal(exponent, height, sign);
            exponent += sign;
            first += sign * height;
            second += sign * height * height;
            cubic += sign * height * height * height;
        } else if (color == 2) {
            residues.horizontal[positive_mod3(exponent)] -= sign;
            height -= sign;
        }
    }

    std::int64_t centered_cubic(int displacement) const {
        return shifted_cubic(displacement, exponent, first, second, cubic);
    }

    bool zero_with(const HeightMoments& tail) const {
        const int end = height + tail.height;
        const int combined_first = first + tail.first + height * tail.exponent;
        return 2 * combined_first == end * (exponent + tail.exponent)
            && centered_cubic(-end) + tail.centered_cubic(2 * height - end) == 0
            && HeightResidues::paired(residues.vertical, end, 0)
                + HeightResidues::paired(tail.residues.vertical, end, height) == 0
            && unit_jet.zero_with(tail.unit_jet)
            && residues.other_directions_zero(tail.residues, exponent, height,
                                               exponent + tail.exponent, end)
            && (!gaussian_join || fourth_root.followed_by(tail.fourth_root).involutive());
    }
};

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

template<Residue prime, bool filter>
struct Sweep {
    explicit Sweep(Residue parameter, int radius)
        : t(parameter), u(power<prime>(t, prime - 2)), s((t + u) % prime),
          p((s + prime - 1) % prime), q((prime + 1 - t) % prime),
          sqb(std::uint64_t(s) * ((prime + 1 - u) % prime) % prime),
          max_depth(radius) {
        for (int period = 1; period <= radius; ++period) {
            divides[period] = radius % period == 0;
        }
    }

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

    static int after_turn(int color, int bit) {
        const int next = color + 1 + bit;
        return next < 3 ? next : next - 3;
    }

    void fill_suffixes() {
        const Matrix identity{1, 0, 0, 0, 1, 0, 0, 0, 1};
        for (int start = 0; start < 3; ++start) {
            for (unsigned turns = 0; turns < suffix_count; ++turns) {
                if (turns & 1) {
                    continue;
                }
                auto right = identity;
                HeightMoments height;
                int current = start;
                for (int shift = suffix_depth - 1; shift >= 1; --shift) {
                    current = after_turn(current, (turns >> shift) & 1);
                    right = product(right, current);
                    if constexpr (filter) {
                        height.append(current, max_depth - shift);
                    }
                }
                if constexpr (filter) {
                    suffix_heights[start][turns / 2] = height;
                }
                for (int i = 0; i != 3; ++i) {
                    for (int j = 0; j != 3; ++j) {
                        suffix_products[start][turns / 2][3*i+j] = right[3*j+i];
                    }
                }
            }
        }
    }

    static Residue trace_suffix(const Matrix& left, const Matrix& right_transpose) {
        if constexpr (prime == mersenne_prime) {
            std::uint64_t middle = 0;
            for (int k = 0; k < 9; k += 3) {
                // Three products fit in 64 bits at the larger prime.
                const auto subtotal = std::uint64_t(left[k]) * right_transpose[k]
                    + std::uint64_t(left[k+1]) * right_transpose[k+1]
                    + std::uint64_t(left[k+2]) * right_transpose[k+2];
                middle += (subtotal & prime) + (subtotal >> 31);
            }
            const auto folded = (middle & prime) + (middle >> 31);
            return folded >= prime ? folded - prime : folded;
        } else {
            std::uint64_t result = 0;
            for (int k = 0; k != 9; ++k) {
                result += std::uint64_t(left[k]) * right_transpose[k];
            }
            return result % prime;
        }
    }

    // At the cutoff every strict increase chooses a period above half
    // the word length. Its remaining inherited bits come from the head.
    // A completion with a strict increase must have its last one at the end.
    void fill_tail_table(const std::string& prefix) {
        unsigned head = 0;
        for (int i = 0; i < suffix_depth; ++i) {
            head = 2 * head + (prefix[i] - '0');
        }
        std::array<std::array<bool, suffix_count>, suffix_depth> after_raise{};
        after_raise[0][0] = true;
        for (int length = 1; length != suffix_depth; ++length) {
            for (unsigned code = 0; code < (1u << length); ++code) {
                int last_raise = length;
                bool allowed = true;
                for (int position = length - 1; position >= 0; --position) {
                    const int expected = (head >> (suffix_depth - last_raise + position)) & 1;
                    const int bit = (code >> position) & 1;
                    if (bit < expected) {
                        allowed = false;
                        break;
                    }
                    if (bit != expected) {
                        last_raise = position;
                    }
                }
                after_raise[length][code] = allowed && last_raise == 0;
            }
        }
        tail_table.resize(suffix_count);
        for (unsigned baseline = 0; baseline < suffix_count; ++baseline) {
            for (unsigned code = baseline + 1; code < suffix_count; ++code) {
                const auto differing = code ^ baseline;
                const int remaining = 31 - __builtin_clz(differing);
                if (after_raise[remaining][code & ((1u << remaining) - 1)]) {
                    tail_table[baseline][__builtin_popcount(code)].push_back(Suffix(code));
                }
            }
        }
    }

    // Continue the current period without any strict increase in the tail.
    static unsigned baseline_suffix(std::uint64_t digits, int period) {
        constexpr auto mask = suffix_count - 1;
        if (period >= suffix_depth) {
            return (digits >> (period - suffix_depth)) & mask;
        }
        const auto repeat = digits & ((1u << period) - 1);
        std::uint64_t code = repeat;
        int length = period;
        while (length < suffix_depth) {
            code = (code << period) | repeat;
            length += period;
        }
        return code >> (length - suffix_depth);
    }

    void test_suffix(const Matrix& left, int start, unsigned code, HeightMoments height) {
        ++tested[max_depth];
        if constexpr (filter) {
            if (!height.zero_with(suffix_heights[start][code / 2])) {
                return;
            }
        }
        if (trace_suffix(left, suffix_products[start][code / 2]) == 1) {
            ++survived[max_depth];
            int current = start;
            for (int shift = suffix_depth - 1; shift >= 1; --shift) {
                current = after_turn(current, (code >> shift) & 1);
                word[max_depth - shift] = char('0' + current);
            }
            std::cout << "candidate ";
            std::cout.write(word.data(), max_depth);
            std::cout << '\n';
        }
    }

    void enumerate_tail(const Matrix& left, int period, int color, int ones, std::uint64_t digits,
                        HeightMoments height) {
        const unsigned baseline = baseline_suffix(digits, period);
        const int limit = std::min(suffix_depth, max_depth / 2 - ones);
        const int residue = (3 - ((max_depth + ones) % 3)) % 3;
        // The count fixes the closing color and the weight bound.
        for (int count = residue; count <= limit; count += 3) {
            for (const unsigned code : tail_table[baseline][count]) {
                test_suffix(left, color, code, height);
            }
        }
        if (divides[period]) {
            const int count = __builtin_popcount(baseline);
            if (count <= limit && count % 3 == residue) {
                test_suffix(left, color, baseline, height);
            }
        }
    }

    // Generate lexicographically least rotations of binary turn words.
    // A zero turn adds one to the current color and a one turn subtracts one.
    void necklaces(const Matrix& left, int position, int period, int color, int ones,
                   const std::string& prefix, std::uint64_t digits, HeightMoments height) {
        if (!tail_table.empty() && max_depth - position + 1 == suffix_depth) {
            enumerate_tail(left, period, color, ones, digits, height);
            return;
        }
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
            const int next = after_turn(color, bit);
            turns[position] = bit;
            auto next_height = height;
            if constexpr (filter) {
                next_height.append(next, position);
            }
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
                if (!divides[closing_period]) {
                    continue;
                }
                ++tested[max_depth];
                if constexpr (filter) {
                    if (!next_height.zero_with(HeightMoments{})) {
                        continue;
                    }
                }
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
            necklaces(product(left, next), position + 1, period_after, next, new_ones, prefix, (digits << 1) | bit, next_height);
        }
    }

    void run_necklaces(const std::string& prefix) {
        if (prefix.size() >= std::size_t(max_depth) || prefix.find_first_not_of("01") != std::string::npos) {
            throw std::runtime_error("turn prefix must be binary and shorter than the length");
        }
        const Matrix identity{1, 0, 0, 0, 1, 0, 0, 0, 1};
        if (prefix.size() >= suffix_depth &&
            prefix.size() <= std::size_t(max_depth - suffix_depth)) {
            fill_suffixes();
            fill_tail_table(prefix);
        }
        word[0] = '0';
        HeightMoments initial;
        initial.append(0, 0);
        necklaces(product(identity, 0), 1, 1, 0, 0, prefix, 0, initial);
        std::cout << "necklace length " << max_depth << " tested " << tested[max_depth]
                  << " survived " << survived[max_depth] << '\n';
    }

    Residue t, u, s, p, q, sqb;
    int max_depth;
    std::array<char, maximum_length + 1> word{};
    std::array<int, maximum_length + 1> turns{};
    std::array<bool, maximum_length + 1> divides{};
    std::array<std::array<Matrix, suffix_count / 2>, 3> suffix_products{};
    std::array<std::array<HeightMoments, suffix_count / 2>, filter ? 3 : 0> suffix_heights{};
    std::vector<std::array<std::vector<Suffix>, suffix_depth + 1>> tail_table;
    std::array<std::uint64_t, maximum_length + 1> tested{}, survived{};
};

#ifndef REFLECTION_INDEX_DEPTH
#define REFLECTION_INDEX_DEPTH 16
#endif
constexpr int index_depth = REFLECTION_INDEX_DEPTH;
static_assert(index_depth >= 16 && index_depth <= 30 && index_depth % 2 == 0);
constexpr unsigned code_count = 1u << index_depth;
constexpr unsigned code_bits = index_depth - 1;
constexpr unsigned code_mask = (1u << code_bits) - 1;
constexpr int tail_limit = index_depth / 2;
using WordCount = std::uint64_t;

constexpr int linear_bits = 10;
constexpr int cubic_bits = 20;
constexpr int pair_bits = 5;
constexpr int tag_bits = 1;
constexpr int residue_bits = std::min(5, std::max(2, 64 - linear_bits - cubic_bits - pair_bits - tag_bits - index_depth));
constexpr int gaussian_bits = gaussian_join ? 2 : 0;
constexpr int cubic_key_bits = std::min(cubic_bits,
    48 - int(code_bits) - pair_bits - tag_bits - residue_bits - gaussian_bits);
constexpr int linear_values = 1 << linear_bits;
constexpr int linear_bias = 1 << (linear_bits - 1);
constexpr std::int64_t cubic_bound = std::int64_t{1} << (cubic_bits - 1);
static_assert(residue_bits >= 2);
static_assert(cubic_key_bits >= 9);

std::uint64_t packed_field(std::int64_t value, unsigned bits) {
    return std::uint64_t(value) & ((std::uint64_t{1} << bits) - 1);
}

// Twice the local height minus the final local height is the difference
// of the signed steps before and after the pivot. After adding the left
// height its magnitude is at most (length+1)/2, hence at most 32.
// At most fifteen labels of any one color occur in the suffix.
std::uint64_t pack(std::int64_t cubic, int pair_sum, int odd_color, int residue, int fourth_root) {
    auto key = packed_field(cubic, cubic_key_bits);
    key = (key << pair_bits) | packed_field(pair_sum, pair_bits);
    key = (key << tag_bits) | (odd_color == 1);
    key = (key << residue_bits) | packed_field(residue, residue_bits);
    return (key << gaussian_bits) | packed_field(fourth_root, gaussian_bits);
}

struct Record {
    std::array<std::uint16_t, 3> words{};

    Record() = default;
    explicit Record(std::uint64_t value)
        : words{static_cast<std::uint16_t>(value), static_cast<std::uint16_t>(value >> 16),
                static_cast<std::uint16_t>(value >> 32)} {}

    std::uint64_t value() const {
        return std::uint64_t(words[0]) | (std::uint64_t(words[1]) << 16)
            | (std::uint64_t(words[2]) << 32);
    }

    bool operator<(const Record& other) const { return value() < other.value(); }
};
static_assert(sizeof(Record) == 6);

using LinearOffsets = std::array<std::uint32_t, linear_values+1>;

struct Bucket {
    std::vector<Record> entries;
    LinearOffsets starts{};

    void insert(std::uint32_t index, std::int64_t cubic, int pair_sum,
                int odd_color, int residue, int fourth_root, unsigned code) {
        const auto key = pack(cubic, pair_sum, odd_color, residue, fourth_root);
        entries[index] = Record((key << code_bits) | (code >> 1));
    }

    void allocate() {
        for (int i = 1; i <= linear_values; ++i) {
            starts[i] += starts[i-1];
        }
        entries.resize(starts.back());
    }

    void sort() {
        for (int i = 0; i < linear_values; ++i) {
            if (starts[i+1] - starts[i] > 1) {
                std::sort(entries.begin() + starts[i], entries.begin() + starts[i+1]);
            }
        }
    }
};

struct HeightRange {
    int lower = -maximum_length;
    int upper = maximum_length;
};

HeightRange bounded_heights(int length, HeightRange requested) {
    const int limit = (length - index_depth + 2) / 2;
    requested.lower = std::max(requested.lower, -limit);
    requested.upper = std::min(requested.upper, limit);
    if (requested.lower > requested.upper) {
        throw std::runtime_error("The requested left height range contains no possible height.");
    }
    return requested;
}

struct TailBlock {
    HeightMoments moments;
    Matrix matrix{};
    int final_color = 0;
};

// An even number of turns before the split keeps the sign convention
// of the second block the same as that of the full suffix.
constexpr int first_block_turns = (index_depth / 2) & ~1;
constexpr int second_block_turns = index_depth - 1 - first_block_turns;
using BlockTable = std::vector<std::array<TailBlock, 3>>;

struct TailParts {
    const TailBlock& first;
    const TailBlock& second;

    int exponent() const { return first.moments.exponent+second.moments.exponent; }
    int height() const { return first.moments.height+second.moments.height; }

    int linear_slot(int left) const {
        const int displacement = left-height();
        return displacement*exponent()+2*(first.moments.first+second.moments.first
            + first.moments.height*second.moments.exponent)+linear_bias;
    }

    std::int64_t centered_cubic(int left) const {
        const int displacement = left-height();
        return first.moments.centered_cubic(displacement)
            + second.moments.centered_cubic(displacement+2*first.moments.height);
    }

    int residue(int left) const {
        const int final_height = left+height();
        return HeightResidues::paired(first.moments.residues.vertical, final_height, left)
            + HeightResidues::paired(second.moments.residues.vertical, final_height,
                                     left+first.moments.height);
    }

    int pair_sum(int omitted) const {
        const auto& unit = first.moments.unit_jet;
        return unit.pair_sums[omitted]+unit.pair_sign(omitted)*second.moments.unit_jet.pair_sums[omitted];
    }

    FourthRoot fourth_root() const {
        return first.moments.fourth_root.followed_by(second.moments.fourth_root);
    }
};

template<Residue prime>
struct MomentIndex {
    using Arithmetic = Sweep<prime, true>;
    int length;
    HeightRange left_heights;
    Arithmetic arithmetic;
    BlockTable first, second;
    std::vector<Bucket> buckets;

    MomentIndex(int n, Residue parameter, HeightRange requested)
        : length(n), left_heights(bounded_heights(n, requested)), arithmetic(parameter, n),
          first(1u << first_block_turns), second(1u << second_block_turns),
          buckets((left_heights.upper-left_heights.lower+1)*3*(2*tail_limit+1)) {
        const Matrix identity{1, 0, 0, 0, 1, 0, 0, 0, 1};
        for (int color = 0; color < 3; ++color) {
            fill_blocks(first, first_block_turns, color, color, 0, identity, {}, 0);
            fill_blocks(second, second_block_turns, color, color, 0, identity, {}, 0);
        }
        constexpr int bucket_count = 3*(2*tail_limit+1);
        for (int left = left_heights.lower; left <= left_heights.upper; ++left) {
            const int start = offset(left, 0, -tail_limit);
            for (unsigned code = 0; code < code_count; ++code) {
                const int color = start_color(code);
                const auto tail = parts(code, color);
                const int slot = tail.linear_slot(left);
                if (slot < 0 || slot >= linear_values) {
                    throw std::logic_error("A suffix linear moment exceeds its index range.");
                }
                auto& bucket = buckets[start+local_offset(color, tail.height())];
                bucket.starts[slot+1] += (left+tail.height()) % 2 == 0 ? 2 : 1;
            }
            std::array<LinearOffsets, bucket_count> cursors;
            for (int i = 0; i < bucket_count; ++i) {
                auto& bucket = buckets[start+i];
                bucket.allocate();
                cursors[i] = bucket.starts;
            }
            for (unsigned code = 0; code < code_count; ++code) {
                const int color = start_color(code);
                const auto tail = parts(code, color);
                const int slot = local_offset(color, tail.height());
                auto& bucket = buckets[start+slot];
                auto& cursor = cursors[slot][tail.linear_slot(left)];
                const auto cubic = tail.centered_cubic(left);
                const int difference = tail.residue(left);
                const int full_height = left + tail.height();
                const auto fourth = gaussian_join ? tail.fourth_root() : FourthRoot{};
                const auto insert = [&](int odd_color) {
                    const int fourth_key = gaussian_join
                        ? FourthRoot::join_key(fourth.translation, full_height, odd_color) : 0;
                    bucket.insert(cursor++, cubic, tail.pair_sum(odd_color),
                                  odd_color, difference, fourth_key, code);
                };
                if (full_height % 2 == 0) {
                    insert(0);
                    insert(1);
                } else {
                    insert(2);
                }
            }
            for (int i = 0; i < bucket_count; ++i) {
                auto& bucket = buckets[start+i];
                for (int slot = 0; slot < linear_values; ++slot) {
                    if (cursors[i][slot] != bucket.starts[slot+1]) {
                        throw std::logic_error("Packed suffix counts disagree with the linear histogram.");
                    }
                }
                bucket.sort();
            }
        }
    }

    static int start_color(unsigned code) {
        // Each turn adds 1 or 2 modulo three. The closing turn ends at zero.
        return positive_mod3(-index_depth-__builtin_popcount(code));
    }

    static unsigned restore_code(unsigned prefix, int color) {
        // A stored suffix omits its final turn, which always ends at color zero.
        const int last = positive_mod3(color + index_depth - 1 + __builtin_popcount(prefix));
        if (last == 0) {
            throw std::logic_error("A stored suffix cannot close to color zero.");
        }
        return (prefix << 1) | (last == 1);
    }

    TailParts parts(unsigned code, int color) const {
        const unsigned bits = code >> 1;
        const auto& prefix = first[bits >> second_block_turns][color];
        const auto& suffix = second[bits & ((1u << second_block_turns)-1)][prefix.final_color];
        return {prefix, suffix};
    }

    void fill_blocks(BlockTable& table, int remaining, int initial, int current, unsigned code,
                     const Matrix& matrix, HeightMoments moments, int position) const {
        if (remaining == 0) {
            table[code][initial] = {moments, matrix, current};
            return;
        }
        for (int bit = 0; bit < 2; ++bit) {
            const int next = Arithmetic::after_turn(current, bit);
            auto extended = moments;
            extended.append(next, position);
            fill_blocks(table, remaining-1, initial, next, (code << 1) | bit,
                        arithmetic.product(matrix, next), extended, position+1);
        }
    }

    static int local_offset(int color, int right) {
        return color*(2*tail_limit+1)+right+tail_limit;
    }

    int offset(int left, int color, int right) const {
        return (left-left_heights.lower)*3*(2*tail_limit+1)+local_offset(color, right);
    }

    const Bucket& bucket(int left, int color, int right) const {
        return buckets[offset(left, color, right)];
    }

    static Residue trace_with_suffix(const Matrix& left, const TailParts& tail) {
        Matrix intermediate{}, transpose{};
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                std::uint64_t sum = 0;
                for (int k = 0; k < 3; ++k) {
                    sum += std::uint64_t(left[3*i+k])*tail.first.matrix[3*k+j];
                }
                intermediate[3*i+j] = sum % prime;
                transpose[3*i+j] = tail.second.matrix[3*j+i];
            }
        }
        return Arithmetic::trace_suffix(intermediate, transpose);
    }
};

struct TailCounts {
    std::array<std::array<std::array<unsigned, 3>, index_depth + 1>, index_depth> cumulative{};

    // After a strict increase in the suffix, only another increase at
    // the final turn can give a period dividing the length. Count the
    // possible next increases by their position and accumulated weight.
    explicit TailCounts(const std::string& prefix) {
        std::array<std::array<unsigned, index_depth>, index_depth> counts{};
        counts[0][0] = 1;
        for (int length = 1; length < index_depth; ++length) {
            int ones = 0;
            for (int raise = 0; raise < length; ++raise) {
                if (prefix[raise] == '0') {
                    for (int rest = 0; rest < length - raise; ++rest) {
                        counts[length][ones + 1 + rest] += counts[length - raise - 1][rest];
                    }
                } else {
                    ++ones;
                }
            }
        }
        for (int length = 0; length < index_depth; ++length) {
            for (int count = 0; count <= index_depth; ++count) {
                if (count > 0) {
                    cumulative[length][count] = cumulative[length][count - 1];
                }
                if (count <= length) {
                    cumulative[length][count][count % 3] += counts[length][count];
                }
            }
        }
    }

    WordCount completions(unsigned baseline, bool period_divides, int limit, int residue) const {
        WordCount count = 0;
        int ones = 0;
        for (int remaining = index_depth - 1; remaining >= 0; --remaining) {
            if ((baseline >> remaining) & 1) {
                ++ones;
            } else if (ones < limit) {
                count += cumulative[remaining][limit - ones - 1][positive_mod3(residue - ones - 1)];
            }
        }
        return count + (period_divides && ones <= limit && ones % 3 == residue);
    }
};

template<Residue prime>
struct IndexedSweep {
    using Arithmetic = Sweep<prime, true>;
    const MomentIndex<prime>& index;
    const std::string& prefix;
    TailCounts counts;
    std::array<bool, maximum_length + 1> divides{};
    std::array<int, maximum_length + 1> turns{};
    std::array<char, maximum_length + 1> word{};
    WordCount tested = 0, survived = 0;
    std::ostream& output;

    IndexedSweep(const MomentIndex<prime>& input, const std::string& shard, std::ostream& out)
        : index(input), prefix(shard), counts(shard), output(out) {
        for (int p = 1; p <= index.length; ++p) {
            divides[p] = index.length % p == 0;
        }
    }

    static unsigned baseline_suffix(std::uint64_t digits, int period) {
        constexpr unsigned mask = code_count - 1;
        if (period >= index_depth) {
            return (digits >> (period - index_depth)) & mask;
        }
        const auto repeat = digits & ((1u << period) - 1);
        std::uint64_t code = repeat;
        int length = period;
        while (length < index_depth) {
            code = (code << period) | repeat;
            length += period;
        }
        return code >> (length - index_depth);
    }

    bool canonical(std::uint64_t full_turns, int period) const {
        for (int remaining = index_depth - 1; remaining >= 0; --remaining) {
            const int bit = (full_turns >> remaining) & 1;
            const int expected = (full_turns >> (remaining + period)) & 1;
            if (bit < expected) {
                return false;
            }
            if (bit > expected) {
                period = index.length - remaining;
            }
        }
        return divides[period];
    }

    void complete(const Matrix& left, int period, int color, int ones, std::uint64_t digits,
                  const HeightMoments& height) {
        const int limit = std::min(index_depth, index.length / 2 - ones);
        const int residue = positive_mod3(-index.length - ones);
        tested += counts.completions(baseline_suffix(digits, period), divides[period], limit, residue);
        const auto pullback = gaussian_join ? height.fourth_root.pullback() : FourthRoot::Translation{};
        // The final height is fixed within each bucket. A lookup then
        // matches the negated prefix moments against the suffix moments.
        for (int end = -tail_limit; end <= tail_limit; ++end) {
            const auto& bucket = index.bucket(height.height, color, end);
            const int full_height = height.height + end;
            const int slot = full_height * height.exponent - 2 * height.first + linear_bias;
            if (slot < 0 || slot >= linear_values) {
                continue;
            }
            const auto begin = bucket.entries.begin() + bucket.starts[slot];
            const auto last = bucket.entries.begin() + bucket.starts[slot+1];
            if (begin == last) {
                continue;
            }
            const auto cubic = -height.centered_cubic(-full_height);
            if (cubic < -cubic_bound || cubic >= cubic_bound) {
                continue;
            }
            const int residue_difference = -HeightResidues::paired(height.residues.vertical, full_height, 0);
            // Color two has odd parity exactly when the signed height is odd.
            const bool odd_height = full_height % 2 != 0;
            const int first_odd_color = odd_height ? 2 : 0;
            const int end_odd_color = odd_height ? 3 : 2;
            for (int odd_color = first_odd_color; odd_color < end_odd_color; ++odd_color) {
                const int pair_sum = height.unit_jet.opposite_suffix(odd_color);
                if (pair_sum < -tail_limit || pair_sum > tail_limit) {
                    continue;
                }
                const int fourth_key = gaussian_join
                    ? FourthRoot::join_key(pullback, full_height, odd_color) : 0;
                const auto key = pack(cubic, pair_sum, odd_color, residue_difference, fourth_key);
                const auto first = std::lower_bound(begin, last, Record(key << code_bits));
                for (auto entry = first; entry != last && (entry->value() >> code_bits) == key; ++entry) {
                    const unsigned encoded = static_cast<unsigned>(entry->value()) & code_mask;
                    const auto code = index.restore_code(encoded, color);
                    const auto tail = index.parts(code, color);
                    const auto& first_moments = tail.first.moments;
                    const auto& second_moments = tail.second.moments;
                    const int parity = height.unit_jet.parity ^ first_moments.unit_jet.parity
                        ^ second_moments.unit_jet.parity;
                    if (parity != (1 << odd_color) || __builtin_popcount(code) > limit
                            || tail.centered_cubic(height.height) != cubic
                            || tail.residue(height.height) != residue_difference
                            || !height.unit_jet.followed_by(first_moments.unit_jet)
                                .area_zero_with(second_moments.unit_jet, odd_color)) {
                        continue;
                    }
                    if (gaussian_join && !height.fourth_root.followed_by(tail.fourth_root()).involutive()) {
                        continue;
                    }
                    const auto residues = first_moments.residues.followed_by(second_moments.residues,
                        first_moments.exponent, first_moments.height);
                    if (!height.residues.other_directions_zero(residues, height.exponent,
                            height.height, height.exponent+tail.exponent(), full_height)
                            || !canonical((digits << index_depth) | code, period)) {
                        continue;
                    }
                    if (index.trace_with_suffix(left, tail) == 1) {
                        ++survived;
                        int current = color;
                        for (int shift = index_depth - 1; shift > 0; --shift) {
                            current = Arithmetic::after_turn(current, (code >> shift) & 1);
                            word[index.length - shift] = char('0' + current);
                        }
                        output << "candidate ";
                        output.write(word.data(), index.length);
                        output << '\n';
                    }
                }
            }
        }
    }

    void recurse(const Matrix& left, int position, int period, int color, int ones,
                 std::uint64_t digits, HeightMoments height) {
        const int remaining = index.length - position + 1 - index_depth;
        const int reach = (remaining + (color != 2)) / 2;
        if (height.height + reach < index.left_heights.lower
                || height.height - reach > index.left_heights.upper) {
            return;
        }
        if (remaining == 0) {
            complete(left, period, color, ones, digits, height);
            return;
        }
        const auto expected = turns[position - period];
        for (int bit = expected; bit <= 1; ++bit) {
            if (std::size_t(position) <= prefix.size() && bit != prefix[position - 1] - '0') {
                continue;
            }
            const int new_ones = ones + bit;
            if (new_ones > index.length / 2) {
                continue;
            }
            const int period_after = bit == expected ? period : position;
            const int next = Arithmetic::after_turn(color, bit);
            turns[position] = bit;
            word[position] = char('0' + next);
            auto extended = height;
            extended.append(next, position);
            recurse(index.arithmetic.product(left, next), position + 1, period_after, next, new_ones,
                    (digits << 1) | bit, extended);
        }
    }

    void run() {
        const Matrix identity{1, 0, 0, 0, 1, 0, 0, 0, 1};
        word[0] = '0';
        HeightMoments initial;
        initial.append(0, 0);
        recurse(index.arithmetic.product(identity, 0), 1, 1, 0, 0, 0, initial);
    }
};

bool admissible_prefix(const std::string& prefix, int length) {
    int period = 1;
    int ones = 0;
    for (int i = 1; i <= int(prefix.size()); ++i) {
        const char bit = prefix[i-1];
        const char inherited = i == period ? '0' : prefix[i-period-1];
        if (bit < inherited) {
            return false;
        }
        if (bit > inherited) {
            period = i;
        }
        ones += bit - '0';
    }
    return ones <= length / 2;
}

void validate_indexed_prefix(int length, const std::string& prefix) {
    if (length < 2 * index_depth - 1 ||
        prefix.size() > std::size_t(length - index_depth) ||
        prefix.find_first_not_of("01") != std::string::npos) {
        throw std::runtime_error("--indexed requires odd length at least " +
            std::to_string(2 * index_depth - 1) + " and a prefix before its suffix");
    }
}

template<Residue prime>
void solve_indexed_prefix(const MomentIndex<prime>& index, const std::string& prefix,
                          std::ostream& output) {
    const int length = index.length;
    WordCount tested = 0;
    WordCount survived = 0;
    if (admissible_prefix(prefix, length)) {
        const int padding = std::max(0, index_depth - 1 - int(prefix.size()));
        std::string shard = prefix + std::string(padding, '0');
        for (unsigned mask = 0; mask < (1u << padding); ++mask) {
            for (int bit = 0; bit < padding; ++bit) {
                shard[shard.size()-1-bit] = char('0' + ((mask >> bit) & 1));
            }
            if (admissible_prefix(shard, length)) {
                IndexedSweep<prime> sweep(index, shard, output);
                sweep.run();
                tested += sweep.tested;
                survived += sweep.survived;
            }
        }
    }
    output << "necklace length " << length << " tested " << tested
           << " survived " << survived << '\n';
}

template<Residue prime>
void run_indexed(Residue parameter, int length, const std::string& prefix, HeightRange heights) {
    validate_indexed_prefix(length, prefix);
    if (!admissible_prefix(prefix, length)) {
        std::cout << "necklace length " << length << " tested 0 survived 0\n";
        return;
    }
    const MomentIndex<prime> index(length, parameter, heights);
    solve_indexed_prefix(index, prefix, std::cout);
}

// Work is independent by prefix. All workers read the same suffix index,
// and each complete result is written to stdout as one framed block.
template<Residue prime>
void run_indexed_batch(Residue parameter, int length, int jobs, HeightRange heights) {
    if (jobs < 1) {
        throw std::runtime_error("require at least one worker");
    }
    std::vector<std::string> prefixes;
    for (std::string prefix; std::getline(std::cin, prefix);) {
        validate_indexed_prefix(length, prefix);
        prefixes.push_back(prefix);
    }
    const MomentIndex<prime> index(length, parameter, heights);
    std::atomic<std::size_t> cursor{0};
    std::mutex output_mutex;
    std::exception_ptr failure;

    auto work = [&] {
        try {
            for (auto i = cursor++; i < prefixes.size(); i = cursor++) {
                const auto& prefix = prefixes[i];
                std::ostringstream result;
                solve_indexed_prefix(index, prefix, result);
                std::lock_guard guard(output_mutex);
                std::cout << "shard " << prefix << '\n' << result.str() << std::flush;
            }
        } catch (...) {
            std::lock_guard guard(output_mutex);
            if (!failure) {
                failure = std::current_exception();
            }
            cursor = prefixes.size();
        }
    };

    std::vector<std::thread> workers;
    try {
        for (int job = 0; job < jobs; ++job) {
            workers.emplace_back(work);
        }
    } catch (...) {
        cursor = prefixes.size();
        for (auto& worker : workers) {
            worker.join();
        }
        throw;
    }
    for (auto& worker : workers) {
        worker.join();
    }
    if (failure) {
        std::rethrow_exception(failure);
    }
}

template<Residue prime, bool filter>
void sweep(int argc, char** argv, bool indexed, HeightRange heights) {
    if (argc < 3 || argc > 5) {
        throw std::runtime_error("usage: reflection_sweep parameter maximum-odd-length [prefix | --necklaces [turn-prefix]] [--prime31] [--moments] [--indexed]");
    }
    const auto parameter = std::stoull(argv[1]);
    const auto radius = std::stoi(argv[2]);
    if (parameter == 0 || parameter >= prime || radius < 3 || radius > maximum_length || radius % 2 == 0) {
        throw std::runtime_error("require a nonzero residue and an odd length from 3 to " +
                                 std::to_string(maximum_length));
    }
    const std::string mode = argc >= 4 ? argv[3] : "0";
    if (mode == "--indexed-batch") {
        if (!indexed || argc != 5) {
            throw std::runtime_error("--indexed-batch takes a worker count and requires --moments --indexed");
        }
        run_indexed_batch<prime>(parameter, radius, std::stoi(argv[4]), heights);
    } else if (mode == "--necklaces") {
        const std::string prefix = argc == 5 ? argv[4] : "";
        if (indexed) {
            run_indexed<prime>(parameter, radius, prefix, heights);
        } else {
            Sweep<prime, filter>(parameter, radius).run_necklaces(prefix);
        }
    } else {
        if (argc == 5) {
            throw std::runtime_error("a fifth argument requires --necklaces");
        }
        if constexpr (filter) {
            throw std::runtime_error("--moments requires --necklaces");
        } else {
            Sweep<prime, filter>(parameter, radius).run(mode);
        }
    }
}

}  // namespace

int main(int argc, char** argv) {
    const bool indexed = argc > 1 && std::string(argv[argc-1]) == "--indexed";
    if (indexed) {
        --argc;
    }
    const bool filter = argc > 1 && std::string(argv[argc-1]) == "--moments";
    if (filter) {
        --argc;
    }
    if (indexed && !filter) {
        throw std::runtime_error("--indexed requires --moments");
    }
    const bool prime31 = argc > 1 && std::string(argv[argc-1]) == "--prime31";
    if (prime31) {
        --argc;
    }
    HeightRange heights;
    if (argc >= 6 && std::string(argv[argc-3]) == "--left-height") {
        if (!indexed) {
            throw std::runtime_error("--left-height requires --indexed");
        }
        heights = {std::stoi(argv[argc-2]), std::stoi(argv[argc-1])};
        argc -= 3;
    }
    if (prime31) {
        if (filter) {
            sweep<mersenne_prime, true>(argc, argv, indexed, heights);
        } else {
            sweep<mersenne_prime, false>(argc, argv, indexed, heights);
        }
    } else if (filter) {
        sweep<default_prime, true>(argc, argv, indexed, heights);
    } else {
        sweep<default_prime, false>(argc, argv, indexed, heights);
    }
}
