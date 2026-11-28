// Exact order-eleven field filter for the single double arc.
#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using Int = std::int64_t;
using Row = std::array<Int, 3>;
using Matrix = std::array<Row, 3>;
constexpr Int modulus = 950000063;
constexpr Int root = 404345829;
constexpr int order = 11;
constexpr std::uint64_t mirror_count = 14641;
static_assert(modulus < 1000000000);

Int residue(Int value) {
    value %= modulus;
    return value < 0 ? value + modulus : value;
}

bool is_prime(Int value) {
    if (value < 2 || value % 2 == 0) return value == 2;
    for (Int divisor = 3; divisor * divisor <= value; divisor += 2)
        if (value % divisor == 0) return false;
    return true;
}

Matrix multiply(const Matrix& left, const Matrix& right) {
    Matrix out{};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            out[i][j] = residue(left[i][0] * right[0][j] + left[i][1] * right[1][j]
                                + left[i][2] * right[2][j]);
    return out;
}

std::size_t reverse_phase_tuple(std::size_t index) {
    std::size_t reverse = 0;
    for (int i = 0; i < 4; ++i) {
        reverse = order * reverse + index % order;
        index /= order;
    }
    return reverse;
}

int main(int argc, char** argv) {
    const bool even = argc == 2 && std::string_view(argv[1]) == "--even";
    if (argc != 1 && !even) return 1;
    if (!is_prime(modulus) || !is_prime(order)) return 1;
    std::array<Int, order> powers{1};
    for (int i = 1; i < order; ++i) powers[i] = residue(powers[i - 1] * root);
    if (root == 1 || residue(powers.back() * root) != 1) return 1;
    auto z = [&](int a) { return powers[(a % order + order) % order]; };
    const Int d = residue(-z(1) - 1 - z(-1));
    const Int b = residue(-z(1) - 1 - z(-1) - z(-2));
    const Int c = residue(1 + z(1));
    const Int g = residue(-d);
    const Int bc = residue(b * c);
    const Matrix identity{{Row{1, 0, 0}, Row{0, 1, 0}, Row{0, 0, 1}}};

    // K_i S for a single T in the arc.
    std::array<Matrix, order> turns{};
    for (int a = 0; a < order; ++a)
        turns[a] = {{Row{0, 1, 0}, Row{d, 0, residue(b * z(a))},
                     Row{residue(c * z(-a)), 0, g}}};
    std::vector<Matrix> blocks;
    for (const Matrix& first : turns)
        for (const Matrix& second : turns)
            for (const Matrix& third : turns)
                for (const Matrix& fourth : turns)
                    blocks.push_back(multiply(multiply(first, second), multiply(third, fourth)));
    if (blocks.size() != mirror_count) return 1;

    std::uint64_t tested = 0;
    for (int m = 0; m < order; ++m) {
        // T A^m T A^(-m) S with first phase zero.
        const Matrix double_turn{{Row{0, 1, 0},
            Row{residue(d*d + bc*z(-m)), 0, residue(b * residue(d*z(m) + g))},
            Row{residue(c * residue(d + g*z(-m))), 0, residue(g*g + bc*z(m))}}};
        const Matrix first = even ? multiply(double_turn, turns[0]) : double_turn;
        std::uint64_t trace_matches = 0, squares = 0;
        for (std::size_t a = 0; a < blocks.size(); ++a) {
            const Matrix left = multiply(first, blocks[a]);
            for (std::size_t b = 0; b < blocks.size(); ++b) {
                const Matrix& right = blocks[b];
                Int trace = 0;
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j) trace += left[i][j] * right[j][i];
                if (residue(trace) != 1) continue;
                ++trace_matches;
                const Matrix matrix = multiply(left, right);
                if (multiply(matrix, matrix) != identity) continue;
                const auto reversed = reverse_phase_tuple(a);
                // Even case: inputs a2,a3,a4,a5 mirror to a4,a3,a2,0.
                const auto mirror = even ? order * (reversed % (order * order * order)) : reversed;
                if (m != 0 || b != mirror) return 1;
                ++squares;
            }
        }
        tested += blocks.size() * blocks.size();
        if (squares != (m == 0 ? mirror_count : 0)) return 1;
        std::cout << "m residue " << m << ": " << trace_matches
                  << " trace-one values, " << squares << " involutions\n";
    }
    std::cout << "Checked " << tested << " residue profiles\n";
    return tested != 2357947691ULL;
}
