// Exact rational rank of the first cyclotomic square derivative.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>
#include <cstdlib>
#include <limits>

using Int = std::int64_t;
using Big = __int128_t;
constexpr int order = 11;
constexpr int mirror_count = 14641;
// Polynomial arrays are in Z[z]/(z^11-1). We project to Phi_11
// after constructing the evaluated formal derivatives.
using Poly = std::array<Int, order>;
using Matrix = std::array<std::array<Poly, 3>, 3>;
using Row = std::array<Int, 5>;
using BigRow = std::array<Big, 5>;

Poly plus(const Poly& a,const Poly& b) {
    Poly out;
    for (int i=0;i<order;++i) out[i]=a[i]+b[i];
    return out;
}

Poly negative(const Poly& p) {
    Poly result;
    for (int i=0;i<order;++i) result[i]=-p[i];
    return result;
}

Poly shift(const Poly& p,int n) {
    Poly out{};
    for (int i=0;i<order;++i) out[(i+n+order)%order]=p[i];
    return out;
}

Poly monomial(Int coeff,int exponent) {
    Poly p{};
    p[(exponent+order)%order]=coeff;
    return p;
}

Matrix identity() {
    Matrix result{};
    for (int i=0;i<3;++i) result[i][i][0]=1;
    return result;
}

Matrix swap() {
    Matrix result{};
    result[0][1][0]=result[1][0][0]=result[2][2][0]=1;
    return result;
}

Matrix mul(const Matrix& a,const Matrix& b) {
    Matrix output{};
    for (int r=0;r<3;++r)
        for (int k=0;k<3;++k)
            for (int c=0;c<3;++c)
                for (int i=0;i<order;++i) {
                    const Int coefficient=a[r][k][i];
                    if (!coefficient) continue;
                    for (int j=0;j<order;++j)
                        output[r][c][(i+j)%order]+=coefficient*b[k][c][j];
                }
    return output;
}

Matrix add(const Matrix& a,const Matrix& b) {
    Matrix output;
    for (int r=0;r<3;++r)
        for (int c=0;c<3;++c) output[r][c]=plus(a[r][c],b[r][c]);
    return output;
}

bool cyclotomic_zero(const Matrix& matrix) {
    for (const auto& row : matrix)
        for (const auto& polynomial : row)
            for (int i=0;i<order-1;++i)
                if (polynomial[i]!=polynomial[order-1]) return false;
    return true;
}

Big absolute(Big a) {
    if (a == std::numeric_limits<Big>::min()) std::abort();
    return a < 0 ? -a : a;
}

Big eliminated(Big x, Big y, Big pivot_x, Big pivot_y) {
    Big first, second, result;
    if (__builtin_mul_overflow(x, y, &first) ||
        __builtin_mul_overflow(pivot_x, pivot_y, &second) ||
        __builtin_sub_overflow(first, second, &result)) std::abort();
    return result;
}

Big gcd(Big x,Big y) {
    x=absolute(x);
    y=absolute(y);
    while (y!=0) {
        Big r=x%y;
        x=y;
        y=r;
    }
    return x;
}

void reduce(BigRow& row) {
    Big common=0;
    for (const auto& value : row) common=gcd(common,value);
    if (common>1) for (auto& value : row) value/=common;
}

// Nuisance derivative columns are 0..3, the interior exponent is column 4.
int rank_certifies_interior(const std::vector<Row>& rows) {
    std::array<BigRow,5> pivots{};
    int rank=0;
    for (const Row& exact : rows) {
        BigRow row{};
        for (int i=0;i<5;++i) row[i]=exact[i];
        for (int i=0;i<5;++i) {
            if (!row[i]) continue;
            if (!pivots[i][i]) {
                if (i==4) return rank;
                reduce(row);
                pivots[i]=std::move(row);
                ++rank;
                break;
            }
            Big x=row[i], y=pivots[i][i];
            for (int j=i;j<5;++j) row[j]=eliminated(y, row[j], x, pivots[i][j]);
            reduce(row);
        }
    }
    return -1;
}

int main(int argc, char** argv) {
    const bool even = argc == 2 && std::string_view(argv[1]) == "--even";
    if (argc != 1 && !even) return 1;
    const int turns = even ? 10 : 9;
    const int first_difference = even ? 6 : 1;
    const Matrix S=swap();
    const Matrix I=identity();
    Matrix D{};
    D[0][0][0]=-1;
    D[1][1][0]=1;
    const Poly d=plus(plus(monomial(-1,-1),monomial(-1,0)),monomial(-1,1));
    const Poly b=plus(d,monomial(-1,-2));
    const Poly c=plus(monomial(1,0),monomial(1,1));
    const Poly g=negative(d);
    const Matrix T{{{I[0][0],Poly{},Poly{}},{Poly{},d,b},{Poly{},c,g}}};
    assert(mul(T,T)==I);
    Matrix TDTS=mul(mul(mul(T,D),T),S);
    Matrix DS=mul(D,S);
    for (auto& row : DS) for (auto& entry : row) entry=negative(entry);
    const Matrix inside_derivative=add(TDTS,DS);
    std::array<Matrix,order> B{}, derivative{};
    for (int a=0;a<order;++a) {
        B[a][0][1][0]=1;
        B[a][1][0]=d;
        B[a][1][2]=shift(b,a);
        B[a][2][0]=shift(c,-a);
        B[a][2][2]=g;
        derivative[a][1][2]=B[a][1][2];
        derivative[a][2][0]=negative(B[a][2][0]);
    }
    std::array<int,5> count{};
    int failed=0;
    for (int i=0;i<order;++i)
        for (int j=0;j<order;++j)
            for (int k=0;k<order;++k)
                for (int l=0;l<order;++l) {
                    const auto phase = even
                        ? std::array<int, 10>{0, 0, i, j, k, l, k, j, i, 0}
                        : std::array<int, 10>{0, i, j, k, l, l, k, j, i, 0};
                    std::array<Matrix, 11> prefix{}, suffix{};
                    prefix[0]=I;
                    for (int a=0;a<turns;++a)
                        prefix[a+1]=mul(prefix[a],a==0?S:B[phase[a]]);
                    suffix[turns]=I;
                    for (int a=turns-1;a>=0;--a)
                        suffix[a]=mul(a==0?S:B[phase[a]],suffix[a+1]);
                    assert(cyclotomic_zero(add(mul(prefix[turns],prefix[turns]),
                        Matrix{{{monomial(-1,0),Poly{},Poly{}},
                                {Poly{},monomial(-1,0),Poly{}},
                                {Poly{},Poly{},monomial(-1,0)}}})));
                    std::array<Matrix,5> derivatives;
                    for (int a=first_difference;a<first_difference+4;++a)
                        derivatives[a-first_difference]=mul(mul(prefix[a],derivative[phase[a]]),suffix[a+1]);
                    derivatives[4]=mul(inside_derivative,suffix[1]);
                    for (Matrix& matrix : derivatives)
                        matrix=add(mul(matrix,prefix[turns]),mul(prefix[turns],matrix));
                    std::vector<Row> rows;
                    for (int r=0;r<3;++r)
                        for (int c=0;c<3;++c)
                            for (int b=0;b<order-1;++b) {
                                Row row;
                                for (int a=0;a<5;++a)
                                    row[a]=derivatives[a][r][c][b]-derivatives[a][r][c][order-1];
                                rows.push_back(row);
                            }
                    int rank=rank_certifies_interior(rows);
                    if (rank<0) {
                        ++failed;
                        if (failed<=20) std::cout << "undecided "<<i<<' '<<j<<' '<<k<<' '<<l<<'\n';
                    } else {
                        ++count[rank];
                    }
                }
    std::cout << count[4] << " mirror profiles have all five columns independent\n";
    return failed != 0 || count[4] != mirror_count;
}
