// Complete order-seven screen with three interior powers and six exterior phases.
#include <algorithm>
#include <array>
#include <string>
#include <cstddef>
#include <cstdint>
#include <iostream>

namespace {

using Int = std::int64_t;
using Matrix = std::array<std::array<Int, 3>, 3>;

constexpr Int modulus = 950000017;
constexpr Int root = 195558816;
constexpr int order = 7;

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

using Shape = std::array<int, 8>;
using Turns = std::array<std::array<Matrix, order>, 8>;
using Phases = std::array<int, 6>;
using Powers = std::array<int, 3>;

struct Counts {
    std::array<std::uint64_t, 4> admissible{};
    std::uint64_t total = 0;
};

void search(const Turns& turns, const Matrix& prefix, const Powers& powers,
            Phases& phases, std::size_t depth, std::size_t fixed, Counts& counts) {
    if (depth == phases.size()) {
        ++counts.total;
        if (trace(prefix) == 1 && multiply(prefix, prefix) == diagonal(1, 1)) {
            int nz = std::count_if(powers.begin(), powers.end(), [](int n){return n != 0;});
            ++counts.admissible[nz];
            for (int exponent : powers) std::cout << exponent << ' ';
            for (std::size_t i=0;i<phases.size();++i)
                std::cout << phases[i] << (i+1==phases.size() ? '\n' : ' ');
        }
        return;
    }
    for (int phase=0; phase<order; ++phase) {
        phases[depth]=phase;
        search(turns, multiply(prefix, turns[depth+fixed][phase]),
               powers, phases, depth+1, fixed, counts);
    }
}

}  // namespace

int main(int argc,char** argv) {
    if (!prime(modulus) || root==1 || power(root,order)!=1) return 1;
    if (argc!=2) return 1;
    const std::string spelling(argv[1]);
    if (spelling.size()!=7 && spelling.size()!=8) return 1;
    const std::size_t fixed=spelling.size()-6;
    Shape shape{};
    int interiors=0;
    for (std::size_t i=0;i<spelling.size();++i) {
        if (spelling[i]<'0' || spelling[i]>'3') return 1;
        shape[i]=spelling[i]-'0';
        interiors+=shape[i];
    }
    if (shape[0]==0 || interiors!=3) return 1;
    const Int inverse=power(root,modulus-2);
    const Int s=residue(-root-inverse), p=residue(s-1);
    const Matrix t={{{1,0,0},{0,p,residue(s*(1+inverse))},{0,residue(1+root),residue(-p)}}};
    const Matrix swap={{{0,1,0},{1,0,0},{0,0,1}}};
    std::array<Matrix, order> diagonals{};
    for (int n=0; n<order; ++n) diagonals[n]=diagonal(power(inverse,n),power(root,n));
    Counts counts;
    for (int m=0; m<order; ++m) for (int n=0; n<order; ++n) for (int h=0; h<order; ++h) {
        const Powers powers{m,n,h};
        Turns turns{};
        int offset=0;
        for (std::size_t i=0; i<spelling.size(); ++i) {
            Matrix core=t;
            int total=0;
            for (int j=0; j<shape[i]; ++j) {
                int exponent=powers[offset++];
                total+=exponent;
                core=multiply(multiply(core,diagonals[exponent]),t);
            }
            for (int a=0; a<order; ++a)
                turns[i][a]=multiply(multiply(multiply(diagonals[a],core),
                                    diagonals[((-total-a)%order+order)%order]),swap);
        }
        Phases phases{};
        Matrix prefix=turns[0][0];
        if (fixed==2) prefix=multiply(prefix,turns[1][0]);
        search(turns,prefix,powers,phases,0,fixed,counts);
    }
    std::cerr << "shape " << spelling << ", " << counts.total << " tuples, candidate counts";
    for (std::uint64_t n : counts.admissible) std::cerr << ' ' << n;
    std::cerr << '\n';
    return counts.total==40353607 ? 0 : 1;
}
