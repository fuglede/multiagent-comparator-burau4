// The two fixed turns are followed by two independently enumerated five-turn blocks.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Int = std::int64_t;
using Row = std::array<Int, 3>;
using Matrix = std::array<Row, 3>;

struct Ring {
    Int p;
    int order;
    Int root;

    Int mod(Int x) const {
        x %= p;
        return x < 0 ? x + p : x;
    }

    Matrix mul(const Matrix& a, const Matrix& b) const {
        Matrix out{};
        for (int i=0; i<3; ++i)
            for (int j=0; j<3; ++j) {
                Int sum = a[i][0]*b[0][j] + a[i][1]*b[1][j] + a[i][2]*b[2][j];
                out[i][j]=mod(sum);
            }
        return out;
    }

    bool prime(Int n) const {
        if (n<2 || n%2==0) return n==2;
        for (Int d=3;d*d<=n;d+=2) if (n%d==0) return false;
        return true;
    }
};

template <size_t length>
void output_index(size_t index, int radix) {
    std::array<int,length> digits{};
    for (size_t i=0;i<length;++i) {
        digits[length-1-i]=index%radix;
        index/=radix;
    }
    for (int d:digits) std::cout << ' ' << d;
}

int main() {
    constexpr Ring field{999999761, 5, 40942994};
    constexpr std::array<std::uint64_t,5> expected{7245,704,696,696,704};
    std::uint64_t tested = 0;
    const int n=field.order;
    if (!field.prime(field.p) || !field.prime(n) || field.p>=1000000000) return 1;
    std::vector<Int> powers(n,1);
    for (int i=1;i<n;++i) powers[i]=field.mod(powers[i-1]*field.root);
    if (field.root==1 || field.mod(powers.back()*field.root)!=1) return 1;
    auto z=[&](int a){return powers[(a%n+n)%n];};
    const Int d=field.mod(-z(1)-1-z(-1));
    const Int b=field.mod(-z(1)-1-z(-1)-z(-2));
    const Int c=1+z(1);
    const Int g=field.mod(-d);
    const Int bc=field.mod(b*c);
    const Matrix identity{{Row{1,0,0},Row{0,1,0},Row{0,0,1}}};
    std::vector<Matrix> turns;
    for (int a=0;a<n;++a)
        turns.push_back({{Row{0,1,0},Row{d,0,field.mod(b*z(a))},
                          Row{field.mod(c*z(-a)),0,g}}});
    std::vector<Matrix> block;
    for (const Matrix& a:turns)
        for (const Matrix& b:turns)
            for (const Matrix& c:turns)
                for (const Matrix& d:turns)
                    for (const Matrix& e:turns)
                        block.push_back(field.mul(field.mul(a,b),field.mul(field.mul(c,d),e)));
    for (int m=0;m<n;++m) {
        const Matrix double_turn{{Row{0,1,0},
            Row{field.mod(d*d+bc*z(-m)),0,field.mod(b*field.mod(d*z(m)+g))},
            Row{field.mod(c*field.mod(d+g*z(-m))),0,field.mod(g*g+bc*z(m))}}};
        const Matrix first=field.mul(double_turn,turns[0]);
        std::uint64_t trace_matches=0,squares=0;
        for (size_t a=0;a<block.size();++a) {
            const Matrix left=field.mul(first,block[a]);
            for (size_t b=0;b<block.size();++b) {
                const Matrix& right=block[b];
                Int tr=0;
                for (int i=0;i<3;++i) for (int j=0;j<3;++j) tr+=left[i][j]*right[j][i];
                if (field.mod(tr)!=1) continue;
                ++trace_matches;
                const Matrix matrix=field.mul(left,right);
                if (field.mul(matrix,matrix)!=identity) continue;
                ++squares;
                std::cout << m;
                output_index<5>(a,n);
                output_index<5>(b,n);
                std::cout << '\n';
            }
        }
        tested += block.size()*block.size();
        if (trace_matches!=expected[m] || squares!=expected[m]) return 1;
        std::cerr << "Residue " << m << " gives " << squares << " candidates\n";
    }
    std::cerr << "Field screen checked " << tested << " profiles\n";
    return tested!=48828125;
}
