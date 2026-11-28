#include "jet_common.hpp"

using Monomial = std::array<int,unknowns>;
using MatrixPoly = std::map<Monomial,Matrix>;
using ScalarPoly = std::map<Monomial,Int>;
using Jet = std::vector<MatrixPoly>;
using Parameterization = std::array<std::array<Int,cols>,unknowns>;

Monomial join(const Monomial& a,const Monomial& b) {
    Monomial result;
    for (int i=0;i<unknowns;++i) result[i]=a[i]+b[i];
    return result;
}

int binomial(int n,int k) {
    int answer=1;
    for (int j=1;j<=k;++j) answer=answer*(n-j+1)/j;
    return answer;
}

Jet compose(const Jet& left,const Jet& right) {
    Jet output(left.size());
    for (std::size_t n=0;n<left.size();++n)
        for (std::size_t j=0;j<=n;++j)
            for (const auto& [a,L]:left[j])
                for (const auto& [b,R]:right[n-j])
                    accumulate(output[n][join(a,b)],multiply(L,R),binomial(n,j));
    return output;
}

Matrix euler_turn(int n,Int scale) {
    Matrix result=turn(false);
    for (auto& row:result)
        for (auto& poly:row)
            for (int i=0;i<order;++i) {
                int exponent=i>1?i-order:i;
                Int multiplier=1;
                for (int j=0;j<n;++j)
                    multiplier=checked_multiply(multiplier,checked_multiply(exponent,scale));
                poly[i]=checked_multiply(poly[i],multiplier);
            }
    return result;
}

Jet differentiated(const std::vector<Factor>& word,const Parameterization& parameters,
                   Int scale,int degree) {
    Jet jet(degree+1);
    jet[0][{}]=identity();
    for (const Factor& factor:word) {
        Jet next(degree+1);
        next[0][{}]=factor.value;
        if (factor.kind==Kind::reflection) {
            for (int n=1;n<=degree;++n) next[n][{}]=euler_turn(n,scale);
        } else if (factor.kind==Kind::diagonal) {
            std::array<Int,cols> linear{};
            for (int variable:factor.variables)
                if (variable>=0)
                    for (int k=0;k<cols;++k)
                        checked_add(linear[k],checked_multiply(factor.sign,parameters[variable][k]));
            ScalarPoly power{{{},1}};
            for (int n=1;n<=degree;++n) {
                ScalarPoly raised;
                for (const auto& [m,coefficient]:power)
                    for (int i=0;i<cols;++i)
                        if (linear[i]) {
                            Monomial term=m;
                            if (i<unknowns) ++term[i];
                            checked_add(raised[term],checked_multiply(coefficient,linear[i]));
                        }
                power=std::move(raised);
                for (const auto& [m,coefficient]:power) {
                    if (!coefficient) continue;
                    Matrix diagonal{};
                    diagonal[0][0]=monomial(n%2?-coefficient:coefficient,-factor.exponent);
                    diagonal[1][1]=monomial(coefficient,factor.exponent);
                    next[n][m]=diagonal;
                }
            }
        }
        jet=compose(jet,next);
    }
    auto square=compose(jet,jet);
    accumulate(square[0][{}],identity(),-1);
    return square;
}

int main(int argc,char** argv) {
    if (argc!=4) return 1;
    Shape shape;
    for (int i=0;i<arc_count;++i) shape[i]=argv[1][i]-'0';
    const int degree=std::stoi(argv[2]);
    if (degree<2 || degree>4) return 1;
    std::ifstream source(argv[3]);
    std::uint64_t profiles=0;
    for (std::string line;std::getline(source,line);) {
        std::istringstream parser(line);
        Parameters residues{};
        Parameterization parameters{};
        Int scale;
        for (int& r:residues) if (!(parser>>r)) return 1;
        if (!(parser>>scale)) return 1;
        for (auto& row:parameters)
            for (Int& q:row) if (!(parser>>q)) return 1;
        auto square=differentiated(factors(shape,residues),parameters,scale,degree);
        std::cout<<"profile "<<profiles++<<'\n';
        for (std::size_t n=0;n<square.size();++n) {
            for (const auto& [m,v]:square[n]) {
                if (v==Matrix{}) continue;
                std::cout<<n;
                for (int a:m) std::cout<<' '<<a;
                std::cout<<':';
                for (int i=0;i<3;++i)
                    for (int j=0;j<3;++j)
                        for (int k=0;k<order;++k)
                            std::cout<<' '<<v[i][j][k];
                std::cout<<'\n';
            }
        }
    }
}
