#include "jet_common.hpp"

constexpr int quadratics=cols*(cols+1)/2;
using Coefficients=std::array<Int,cols>;
using Polynomial=std::array<mpz_class,quadratics>;
using Parameterization=std::array<Coefficients,unknowns>;

int index(int i,int j) {
    if (i>j) std::swap(i,j);
    return i*cols-i*(i-1)/2+j-i;
}

Matrix second_turn() {
    Matrix result=turn(false);
    result[0][0][0]=result[1][1][0]=result[1][2][0]=result[2][1][0]=result[2][2][0]=0;
    result[1][2][order-2]=-4;
    return result;
}

bool matrix_zero(const Matrix& matrix) {
    for (const auto& row:matrix)
        for (const auto& poly:row)
            for (Int c:poly)
                if (c) return false;
    return true;
}

struct SecondJet {
    Matrix value=identity();
    std::array<Matrix,cols> first{};
    std::array<Matrix,quadratics> second{};
};

SecondJet compute_jet(const std::vector<Factor>& word,const Parameterization& parameters,Int scale) {
    SecondJet jet;
    for (const Factor& factor:word) {
        auto old=std::move(jet);
        jet=SecondJet{};
        jet.value=multiply(old.value,factor.value);
        for (int j=0;j<cols;++j)
            if (!matrix_zero(old.first[j])) jet.first[j]=multiply(old.first[j],factor.value);
        for (int j=0;j<quadratics;++j)
            if (!matrix_zero(old.second[j])) jet.second[j]=multiply(old.second[j],factor.value);
        if (factor.kind==Kind::axis) continue;
        Coefficients e{};
        Matrix first,second;
        if (factor.kind==Kind::reflection) {
            e[unknowns]=scale;
            first=turn(true);
            second=second_turn();
        } else {
            for (int variable:factor.variables)
                if (variable>=0)
                    for (int i=0;i<cols;++i)
                        checked_add(e[i], checked_multiply(factor.sign, parameters[variable][i]));
            first=diagonal(factor.exponent,true);
            second=diagonal(factor.exponent,false);
            second[2][2][0]=0;
        }
        Matrix from_first=multiply(old.value,first);
        Matrix from_second=multiply(old.value,second);
        for (int i=0;i<cols;++i) {
            if (!e[i]) continue;
            accumulate(jet.first[i],from_first,e[i]);
            for (int j=i;j<cols;++j)
                if (e[j]) accumulate(jet.second[index(i,j)],from_second,checked_multiply(checked_multiply(e[i],e[j]),i==j?1:2));
        }
        for (int i=0;i<cols;++i) {
            if (matrix_zero(old.first[i])) continue;
            Matrix product=multiply(old.first[i],first);
            for (int j=0;j<cols;++j)
                if (e[j]) accumulate(jet.second[index(i,j)],product,checked_multiply(2,e[j]));
        }
    }
    return jet;
}

std::array<Matrix,quadratics> square_second(const SecondJet& jet) {
    std::array<Matrix,quadratics> square{};
    for (int i=0;i<cols;++i)
        for (int j=i;j<cols;++j) {
            int degree=index(i,j);
            square[degree]=multiply(jet.second[degree],jet.value);
            accumulate(square[degree],multiply(jet.value,jet.second[degree]));
            accumulate(square[degree],multiply(jet.first[i],jet.first[j]),2);
            if (i!=j)
                accumulate(square[degree],multiply(jet.first[j],jet.first[i]),2);
        }
    return square;
}

struct QuadraticSpace {
    std::array<Polynomial,quadratics> basis{};
    int rank=0;
    bool reduce(Polynomial& row,bool insert) {
        for (int i=0;i<quadratics;++i) {
            if (row[i]==0) continue;
            if (basis[i][i]==0) {
                if (!insert) return false;
                content_reduce(row,i);
                basis[i]=std::move(row);
                ++rank;
                return false;
            }
            mpz_class left=row[i],right=basis[i][i];
            for (int j=i;j<quadratics;++j) row[j]=right*row[j]-left*basis[i][j];
            content_reduce(row,i+1);
        }
        return true;
    }
};

Polynomial product_expressions(const Coefficients& a,const Coefficients& b) {
    Polynomial output{};
    for (int i=0;i<cols;++i)
        for (int j=0;j<cols;++j)
            output[index(i,j)]+=mpz_class(a[i])*mpz_class(b[j]);
    return output;
}

int main(int argc,char** argv) {
    if (argc!=3) return 1;
    const std::string shape_label(argv[1]);
    if (shape_label.size()!=arc_count) return 1;
    Shape shape;
    for (int i=0;i<arc_count;++i) shape[i]=shape_label[i]-'0';
    std::ifstream file(argv[2]);
    if (!file) return 1;
    const auto arcs=describe(shape);
    std::map<std::string,int> counts;
    for (std::string line;std::getline(file,line);) {
        Parameters profile{};
        Parameterization parameters{};
        std::istringstream parser(line);
        for (int& x:profile) if (!(parser>>x) || x<0 || x>=order) return 1;
        std::string arrow;
        if (!(parser>>arrow) || arrow!="->") return 1;
        std::array<Expression,unknowns> rational_parameters{};
        mpz_class scale=1;
        for (auto& row:rational_parameters) {
            char before,after;
            if (!(parser>>before) || before!='[') return 1;
            for (Rational& x:row) {
                if (!(parser>>x)) return 1;
                x.canonicalize();
                scale=lcm(scale,x.get_den());
            }
            if (!(parser>>after) || after!=']') return 1;
        }
        if (!scale.fits_slong_p()) return 1;
        for (int i=0;i<unknowns;++i)
            for (int j=0;j<cols;++j) {
                Rational scaled=rational_parameters[i][j]*scale;
                if (scaled.get_den()!=1) return 1;
                mpz_class value=scaled.get_num();
                if (!value.fits_slong_p()) return 1;
                parameters[i][j]=value.get_si();
            }
        const auto jet=compute_jet(factors(shape,profile),parameters,scale.get_si());
        for (const Matrix& derivative:jet.first) {
            Matrix differential=multiply(derivative,jet.value);
            accumulate(differential,multiply(jet.value,derivative));
            if (differential != Matrix{}) return 1;
        }
        auto square=square_second(jet);
        QuadraticSpace space;
        for (int r=0;r<3;++r)
            for (int c=0;c<3;++c)
                for (int k=0;k<order;++k) {
                    Polynomial row;
                    for (int j=0;j<quadratics;++j) row[j]=square[j][r][c][k];
                    space.reduce(row,true);
                }
        bool closed=false;
        std::string closure;
        Coefficients one{};
        one[unknowns]=1;
        auto entails_product=[&](const Coefficients& left,const Coefficients& right) {
            Polynomial target=product_expressions(left,right);
            return space.reduce(target,false);
        };
        if (entails_product(one,one)) {
            closed=true;
            closure="unit";
        }
        for (int i=0;i<interior_count;++i) {
            if (entails_product(one,parameters[i])) {
                closed=true;
                closure="linear zero";
            }
            for (int j=i;j<interior_count;++j) {
                if (entails_product(parameters[i],parameters[j])) {
                    closed=true;
                    closure="quadratic zero";
                }
            }
        }
        if (!closed) {
            auto entails=[&](const Coefficients& difference) {
                if (entails_product(difference,one)) return true;
                for (int i=0;i<interior_count;++i)
                    if (entails_product(difference,parameters[i])) return true;
                return false;
            };
            for (int chosen=0;chosen<arc_count;++chosen) {
                if (arcs[chosen].inner.size()%2==0 || !tail_has_plane_projection(arcs,chosen)) continue;
                bool palindrome=true;
                for (int j=1;j<=arc_count/2 && palindrome;++j) {
                    const Arc& left=arcs[(chosen+j)%arc_count];
                    const Arc& right=arcs[(chosen-j+arc_count)%arc_count];
                    if (left.inner.size()!=right.inner.size()) {
                        palindrome=false;
                        break;
                    }
                    Coefficients phases{};
                    if (left.phase>=0) phases=parameters[left.phase];
                    if (right.phase>=0)
                        for (int k=0;k<cols;++k) checked_add(phases[k],-parameters[right.phase][k]);
                    for (int i:left.inner)
                        for (int k=0;k<cols;++k) checked_add(phases[k],parameters[i][k]);
                    if (!entails(phases)) {
                        palindrome=false;
                        break;
                    }
                    for (std::size_t m=0;m<left.inner.size();++m) {
                        Coefficients pair=parameters[left.inner[m]];
                        for (int k=0;k<cols;++k)
                            checked_add(pair[k],parameters[right.inner[right.inner.size()-1-m]][k]);
                        if (!entails(pair)) palindrome=false;
                    }
                }
                if (palindrome) {
                    closed=true;
                    closure="inverse-paired tail";
                    break;
                }
            }
        }
        if (closed) {
            ++counts[std::to_string(space.rank)+" closes "+closure];
        } else {
            ++counts[std::to_string(space.rank)+" survives"];
            std::cout<<line<<'\n';
            for (const Polynomial& row:space.basis) {
                bool any=false;
                for (int i=0;i<cols;++i)
                    for (int j=i;j<cols;++j)
                        if (row[index(i,j)]!=0) {
                            std::cout<<'('<<i<<','<<j<<"):"<<row[index(i,j)]<<' ';
                            any=true;
                        }
                if (any) std::cout<<'\n';
            }
        }
    }
    for (const auto& [key,total]:counts) std::cerr<<key<<' '<<total<<'\n';
}
