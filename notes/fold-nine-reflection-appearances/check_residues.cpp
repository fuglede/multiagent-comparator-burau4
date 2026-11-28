// Exact phase enumeration for eight odd gaps with a single double arc.
#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>

namespace {

using Int = std::int64_t;
using Matrix = std::array<std::array<Int, 3>, 3>;

constexpr Int modulus = 950000063;
constexpr Int root = 404345829;
constexpr int order = 11;

Int residue(Int value) {
    value %= modulus;
    return value < 0 ? value + modulus : value;
}

Int power(Int base, Int exponent) {
    Int result = 1;
    for (; exponent; exponent /= 2, base = residue(base * base)) {
        if (exponent % 2) {
            result = residue(result * base);
        }
    }
    return result;
}

bool prime(Int value) {
    if (value < 2 || value % 2 == 0) {
        return value == 2;
    }
    for (Int divisor = 3; divisor * divisor <= value; divisor += 2) {
        if (value % divisor == 0) {
            return false;
        }
    }
    return true;
}

Matrix multiply(const Matrix& left, const Matrix& right) {
    Matrix result{};
    for (int row = 0; row < 3; ++row) {
        for (int column = 0; column < 3; ++column) {
            Int entry = 0;
            for (int inner = 0; inner < 3; ++inner) {
                entry += left[row][inner] * right[inner][column];
            }
            result[row][column] = residue(entry);
        }
    }
    return result;
}

Matrix diagonal(Int x, Int y) {
    return {{{x, 0, 0}, {0, y, 0}, {0, 0, 1}}};
}

Int trace(const Matrix& x) {
    return residue(x[0][0] + x[1][1] + x[2][2]);
}

struct Counts {
    std::uint64_t tested = 0;
    std::uint64_t survivors = 0;
    std::uint64_t unexpected = 0;
};

void search(const std::array<Matrix, order>& turns, const Matrix& prefix, int interior,
            std::array<int, 6>& phases, std::size_t depth, Counts& counts) {
    if (depth == phases.size()) {
        ++counts.tested;
        if (trace(prefix) == 1) {
            ++counts.survivors;
            const bool palindrome = phases[0] == phases[4]
                && phases[1] == phases[3] && phases[5] == 0;
            counts.unexpected += interior != 0 || !palindrome;
        }
        return;
    }
    for (int phase = 0; phase < order; ++phase) {
        phases[depth] = phase;
        search(turns, multiply(prefix, turns[phase]), interior, phases, depth + 1, counts);
    }
}

}  // namespace

int main() {
    if (!prime(modulus) || root == 1 || power(root, order) != 1) {
        return 1;
    }

    const Int inverse = power(root, modulus - 2);
    const Int s = residue(-root - inverse);
    const Int p = residue(s - 1);
    const Matrix t = {{{1, 0, 0}, {0, p, residue(s * (1 + inverse))},
                       {0, residue(1 + root), residue(-p)}}};
    const Matrix swap = {{{0, 1, 0}, {1, 0, 0}, {0, 0, 1}}};
    const Matrix identity = diagonal(1, 1);
    if (multiply(t, t) != identity || multiply(swap, swap) != identity) {
        return 1;
    }

    std::array<Matrix, order> turns{};
    for (int a = 0; a < order; ++a) {
        const Int z = power(root, a);
        const Int iz = power(inverse, a);
        turns[a] = multiply(multiply(multiply(diagonal(iz, z), t), diagonal(z, iz)), swap);
    }

    for (int m = 0; m < order; ++m) {
        const Int z = power(root, m);
        const Int iz = power(inverse, m);
        const Matrix a = diagonal(iz, z);
        const Matrix ai = diagonal(z, iz);
        const Matrix first = multiply(multiply(multiply(multiply(t, a), t), ai), swap);
        Counts counts{};
        std::array<int, 6> phases{};
        search(turns, multiply(first, turns[0]), m, phases, 0, counts);
        const std::uint64_t expected_survivors = m == 0 ? 1331 : 0;
        std::cout << "m residue " << m << ": " << counts.survivors
                  << " trace-one values / " << counts.tested << " phase tuples\n";
        if (counts.tested != 1771561 || counts.survivors != expected_survivors
                || counts.unexpected != 0) {
            return 1;
        }
    }
}
