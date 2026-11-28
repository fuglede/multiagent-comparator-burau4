#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>

using Int = std::int64_t;
using Row = std::array<Int, 3>;
using Matrix = std::array<Row, 3>;
using Parameters = std::array<int, 11>;
#ifndef BURAU_CYCLIC_ORDER
#define BURAU_CYCLIC_ORDER 7
#endif
constexpr int order = BURAU_CYCLIC_ORDER;
static_assert(order == 5 || order == 7);
constexpr Int modulus = order == 5 ? 999999761 : 999999883;
constexpr Int root = order == 5 ? 40942994 : 144787528;
#ifndef BURAU_ARC_COUNT
#define BURAU_ARC_COUNT 10
#endif
constexpr int turns = BURAU_ARC_COUNT;
static_assert(turns == 8 || turns == 10);
constexpr int interior_count = 13 - turns;
constexpr std::uint64_t tuples = order == 5 ? 48828125 : 1977326743;

Int rem(Int n) {
    n %= modulus;
    return n < 0 ? n + modulus : n;
}

Matrix multiply(const Matrix& a, const Matrix& b) {
    Matrix out{};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            out[i][j] = rem(a[i][0] * b[0][j] + a[i][1] * b[1][j] + a[i][2] * b[2][j]);
    return out;
}

bool prime(Int n) {
    if (n < 2 || n % 2 == 0) return n == 2;
    for (Int d = 3; d*d <= n; d += 2)
        if (n % d == 0) return false;
    return true;
}

std::size_t cardinality(int variables) {
    std::size_t n = 1;
    for (int i = 0; i < variables; ++i) n *= order;
    return n;
}

void decode(Parameters& profile, const std::vector<int>& variables, std::size_t index) {
    for (auto i = variables.rbegin(); i != variables.rend(); ++i) {
        profile[*i] = index % order;
        index /= order;
    }
    if (index != 0) std::abort();
}

struct Blocks {
    std::vector<Matrix> matrix;
    std::vector<int> variables;
};

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    const std::string_view shape(argv[1]);
    if (shape.size() != turns || shape[0] < '1') return 1;
    if (!prime(modulus) || !prime(order)) return 1;
    std::array<Int, order> powers{1};
    for (int i = 1; i < order; ++i) powers[i] = rem(powers[i-1] * root);
    if (root == 1 || rem(powers.back() * root) != 1) return 1;
    auto z = [&](int a) { return powers[(a % order + order) % order]; };
    auto axis = [&](int a) {
        return Matrix{{Row{z(-a), 0, 0}, Row{0, z(a), 0}, Row{0, 0, 1}}};
    };
    const Int d = rem(-z(1)-1-z(-1));
    const Int b = rem(-z(1)-1-z(-1)-z(-2));
    const Int c = rem(1+z(1));
    const Int g = rem(-d);
    const Matrix T{{Row{1,0,0}, Row{0,d,b}, Row{0,c,g}}};
    const Matrix S{{Row{0,1,0}, Row{1,0,0}, Row{0,0,1}}};
    const Matrix I = axis(0);
    if (multiply(T,T) != I) return 1;

    std::array<Blocks, turns> arcs;
    int total_inner = 0, split = 0, prefix_variables = 0;
    for (int i = 0; i < turns; ++i) {
        const int interiors = shape[i]-'0';
        if (interiors < 0 || interiors > interior_count || total_inner + interiors > interior_count) return 1;
        const int first_inner = total_inner;
        auto& arc = arcs[i];
        for (int j = 0; j < interiors; ++j) arc.variables.push_back(total_inner++);
        if (i > 1) arc.variables.push_back(i + interior_count - 2);
        prefix_variables += arc.variables.size();
        if (prefix_variables <= 6) split = i + 1;
        for (std::size_t index = 0; index < cardinality(arc.variables.size()); ++index) {
            Parameters profile{};
            decode(profile, arc.variables, index);
            const int start = i > 1 ? profile[i + interior_count - 2] : 0;
            Matrix result = multiply(axis(start), T);
            int total = start;
            for (int j = 0; j < interiors; ++j) {
                const int inner = profile[first_inner + j];
                result = multiply(multiply(result, axis(inner)), T);
                total += inner;
            }
            arc.matrix.push_back(multiply(multiply(result, axis(-total)), S));
        }
    }
    if (total_inner != interior_count || split == 0 || split == turns) return 1;
    auto block = [&](int from, int to) {
        Blocks product{{I}, {}};
        for (int i = from; i < to; ++i) {
            Blocks result;
            result.variables = product.variables;
            result.variables.insert(result.variables.end(), arcs[i].variables.begin(), arcs[i].variables.end());
            result.matrix.reserve(product.matrix.size() * arcs[i].matrix.size());
            for (const Matrix& first : product.matrix)
                for (const Matrix& second : arcs[i].matrix)
                    result.matrix.push_back(multiply(first, second));
            product = std::move(result);
        }
        return product;
    };
    auto left = block(0, split);
    auto right = block(split, turns);
    if (left.matrix.size() * right.matrix.size() != tuples) return 1;

    std::array<std::uint64_t,interior_count+1> trace_count{}, square_count{};
    for (std::size_t l = 0; l < left.matrix.size(); ++l) {
        const Matrix& x = left.matrix[l];
        for (std::size_t r = 0; r < right.matrix.size(); ++r) {
            const Matrix& y = right.matrix[r];
            Int trace = 0;
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j) trace += x[i][j] * y[j][i];
            if (rem(trace) != 1) continue;
            Parameters profile{};
            decode(profile, left.variables, l);
            decode(profile, right.variables, r);
            int nonzero = 0;
            for (int i=0;i<interior_count;++i) nonzero += profile[i]!=0;
            ++trace_count[nonzero];
            const Matrix product = multiply(x, y);
            if (multiply(product, product) != I) continue;
            ++square_count[nonzero];
            for (int n : profile) std::cout << n << ' ';
            std::cout << '\n';
        }
    }
    std::cerr << shape << " checked " << tuples << " profiles\n";
    for (int i = 0; i <= interior_count; ++i)
        std::cerr << i << ' ' << trace_count[i] << ' ' << square_count[i] << '\n';
}
