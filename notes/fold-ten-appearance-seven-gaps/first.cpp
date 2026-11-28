// Direct first jets at a seventh root from the product rule in the cyclic polynomial ring.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <numeric>
#include <string>

using Z=std::int64_t;
constexpr int order=7, directions=10;
using Polynomial=std::array<Z,order>;
using Matrix=std::array<std::array<Polynomial,3>,3>;

int index(int n) { n%=order; return n<0 ? n+order : n; }
Polynomial point(int exponent,Z coefficient=1) {
    Polynomial result{};
    result[index(exponent)]=coefficient;
    return result;
}
Polynomial plus(Polynomial left,const Polynomial& right,Z sign=1) {
    for (int i=0;i<order;++i) left[i]+=sign*right[i];
    return left;
}
Polynomial mul(const Polynomial& left,const Polynomial& right) {
    Polynomial result{};
    for (int i=0;i<order;++i)
        if (left[i])
            for (int j=0;j<order;++j) result[(i+j)%order]+=left[i]*right[j];
    return result;
}
Polynomial bar(const Polynomial& p) {
    Polynomial result{};
    for (int i=0;i<order;++i) result[index(-i)]=p[i];
    return result;
}
Matrix product(const Matrix& a,const Matrix& b) {
    Matrix result{};
    for (int i=0;i<3;++i)
        for (int j=0;j<3;++j)
            for (int k=0;k<3;++k) result[i][j]=plus(result[i][j],mul(a[i][k],b[k][j]));
    return result;
}
Matrix plus(Matrix a,const Matrix& b) {
    for (int i=0;i<3;++i)
        for (int j=0;j<3;++j) a[i][j]=plus(a[i][j],b[i][j]);
    return a;
}
struct Jet { Matrix value{}; std::array<Matrix,directions> derivative{}; };
Jet mul(const Jet& a,const Jet& b) {
    Jet result{};
    result.value=product(a.value,b.value);
    for (int i=0;i<directions;++i)
        result.derivative[i]=plus(product(a.derivative[i],b.value),product(a.value,b.derivative[i]));
    return result;
}
Jet A(int r,int axis,int sign=1) {
    Jet result{};
    result.value[0][0]=point(-sign*r);
    result.value[1][1]=point(sign*r);
    result.value[2][2]=point(0);
    result.derivative[axis][0][0]=point(-sign*r,-sign);
    result.derivative[axis][1][1]=point(sign*r,sign);
    return result;
}
std::array<Z,order-1> reduce(const Polynomial& p) {
    std::array<Z,order-1> result{};
    for (int i=0;i<order-1;++i) result[i]=p[i]-p.back();
    return result;
}
bool zero(const Polynomial& p) {
    for (int i=0;i<order-1;++i)
        if (p[i]!=p.back()) return false;
    return true;
}
Polynomial trace(const Matrix& g) { return plus(plus(g[0][0],g[1][1]),g[2][2]); }

void emit(const std::array<Polynomial,directions>& row) {
    std::array<std::array<Z,order-1>,directions> columns{};
    for (int k=0;k<directions;++k) columns[k]=reduce(row[k]);
    for (int j=0;j<order-1;++j) {
        Z divisor=0;
        for (int k=0;k<directions;++k) divisor=std::gcd(divisor,columns[k][j]);
        if (!divisor) continue;
        for (int k=0;k<directions;++k)
            std::cout<<columns[k][j]/divisor<<(k+1==directions ? '\n' : ' ');
    }
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    std::string shape(argv[1]);
    if (shape.size()!=7 && shape.size()!=8) return 2;
    const int fixed=static_cast<int>(shape.size())-6;
    int sum=0;
    for (char c:shape) {
        if (c<'0' || c>'3') return 2;
        sum+=c-'0';
    }
    if (sum!=3) return 2;
    const Polynomial one=point(0), z=point(1), zi=point(-1);
    const Polynomial s=plus(point(1,-1),point(-1,-1));
    const Polynomial ds=plus(point(1,-1),zi);
    const Polynomial p=plus(s,one,-1);
    Jet turn{},swap{},identity{};
    turn.value[0][0]=one;
    turn.value[1][1]=p;
    turn.value[1][2]=mul(s,plus(one,zi));
    turn.value[2][1]=plus(one,z);
    turn.value[2][2]=plus({},p,-1);
    turn.derivative[0][1][1]=ds;
    turn.derivative[0][1][2]=plus(mul(ds,plus(one,zi)),mul(s,zi),-1);
    turn.derivative[0][2][1]=z;
    turn.derivative[0][2][2]=plus({},ds,-1);
    swap.value[0][1]=swap.value[1][0]=swap.value[2][2]=one;
    for (int i=0;i<3;++i) identity.value[i][i]=one;
    std::array<int,directions-1> residues{};
    while (std::cin>>residues[0]) {
        for (std::size_t i=1;i<residues.size();++i)
            if (!(std::cin>>residues[i])) return 1;
        for (int r:residues)
            if (r<0 || r>=order) return 2;
        Jet g=identity;
        int inner=1;
        for (int i=0;i<static_cast<int>(shape.size());++i) {
            const int axis=4+i-fixed;
            Jet arc=i>=fixed ? A(residues[axis-1],axis) : identity;
            arc=mul(arc,turn);
            int start=inner;
            for (int k=0;k<shape[i]-'0';++k,++inner)
                arc=mul(mul(arc,A(residues[inner-1],inner)),turn);
            for (int j=start;j<inner;++j)
                arc=mul(arc,A(residues[j-1],j,-1));
            if (i>=fixed) arc=mul(arc,A(residues[axis-1],axis,-1));
            g=mul(mul(g,arc),swap);
        }
        if (inner!=4) return 1;
        const bool trace_zero=zero(plus(trace(g.value),one,-1));
        bool hermitian=true;
        for (int i=0;i<3;++i)
            for (int j=i;j<3;++j) {
                const auto& ji=(i==2 ? s : one);
                const auto& jj=(j==2 ? s : one);
                hermitian=hermitian && zero(plus(mul(ji,g.value[i][j]),mul(bar(g.value[j][i]),jj),-1));
            }
        std::cout<<"profile";
        for (int r:residues) std::cout<<' '<<r;
        std::cout<<' '<<(trace_zero && hermitian)<<'\n';
        if (!trace_zero || !hermitian) continue;
        std::array<Polynomial,directions> row{};
        for (int k=0;k<directions;++k) row[k]=trace(g.derivative[k]);
        emit(row);
        for (int i=0;i<3;++i)
            for (int j=i;j<3;++j) {
                const auto& ji=(i==2 ? s : one);
                const auto& jj=(j==2 ? s : one);
                for (int k=0;k<directions;++k) {
                    row[k]=plus(mul(ji,g.derivative[k][i][j]),mul(bar(g.derivative[k][j][i]),jj));
                    if (k==0 && i==2) row[k]=plus(row[k],mul(ds,g.value[i][j]));
                    if (k==0 && j==2) row[k]=plus(row[k],mul(bar(g.value[j][i]),ds),-1);
                }
                emit(row);
            }
    }
    return std::cin.eof() ? 0 : 1;
}
