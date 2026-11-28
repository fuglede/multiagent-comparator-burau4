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

SecondJet compute_jet(const std::vector<Factor>& word,const Parameterization& parameters) {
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
            e[unknowns]=1;
            first=turn(true);
            second=second_turn();
        } else {
            for (int i = 0; i < cols; ++i)
                e[i] = checked_multiply(factor.sign, parameters[factor.parameter][i]);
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
                if (e[j]) accumulate(jet.second[index(i,j)],from_second,checked_multiply(checked_multiply(e[i], e[j]), i == j ? 1 : 2));
        }
        for (int i=0;i<cols;++i) {
            if (matrix_zero(old.first[i])) continue;
            Matrix product=multiply(old.first[i],first);
            for (int j=0;j<cols;++j)
                if (e[j]) accumulate(jet.second[index(i,j)],product,checked_multiply(2, e[j]));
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
                reduce_content(row,i);
                basis[i]=std::move(row);
                ++rank;
                return false;
            }
            mpz_class left=row[i],right=basis[i][i];
            for (int j=i;j<quadratics;++j) row[j]=right*row[j]-left*basis[i][j];
            reduce_content(row,i+1);
        }
        return true;
    }
};

Polynomial product_expressions(const Coefficients& a,const Coefficients& b) {
    Polynomial output{};
    for (int i=0;i<cols;++i)
        for (int j=0;j<cols;++j)
            output[index(i,j)] += mpz_class(a[i]) * mpz_class(b[j]);
    return output;
}

int main(int argc,char** argv) {
    if (argc != 2) return 1;
    std::ifstream file(argv[1]);
    if (!file) return 1;
    std::map<std::string,int> counts;
    for (std::string line;std::getline(file,line);) {
        Parameters profile{};
        Parameterization parameters{};
        std::istringstream parser(line);
        for (int& x:profile) if (!(parser>>x)) return 1;
        std::string arrow;
        if (!(parser>>arrow) || arrow!="->") return 1;
        for (auto& row:parameters) {
            char before,after;
            if (!(parser>>before) || before!='[') return 1;
            for (Int& x:row) if (!(parser>>x)) return 1;
            if (!(parser>>after) || after!=']') return 1;
        }
        const auto jet=compute_jet(factors(profile),parameters);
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
        Polynomial square_of_interior = product_expressions(parameters[0], parameters[0]);
        if (space.reduce(square_of_interior, false)) {
            ++counts["m squared"];
            continue;
        }
        Coefficients one{};
        one[unknowns] = 1;
        Polynomial interior = product_expressions(parameters[0], one);
        if (!space.reduce(interior, false)) return 1;
        ++counts["m"];
    }
    for (const auto& [key, total] : counts)
        std::cerr << "Second derivative forces " << key << " zero in " << total << " profiles\n";
    const decltype(counts) expected{{"m", 1}, {"m squared", 4}};
    return counts != expected;
}
