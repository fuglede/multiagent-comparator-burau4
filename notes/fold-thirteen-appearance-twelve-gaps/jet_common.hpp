#pragma once

#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
#include <gmpxx.h>

#ifndef BURAU_CYCLIC_ORDER
#define BURAU_CYCLIC_ORDER 7
#endif
constexpr int order = BURAU_CYCLIC_ORDER;
static_assert(order == 5 || order == 7 || order == 11);
#ifndef BURAU_ARC_COUNT
#define BURAU_ARC_COUNT 12
#endif
constexpr int arc_count = BURAU_ARC_COUNT;
static_assert(arc_count == 8 || arc_count == 10 || arc_count == 12);
constexpr int interior_count = 13 - arc_count;
constexpr int unknowns = 11;
constexpr int cols = unknowns + 1;
using Int = std::int64_t;
using Poly = std::array<Int, order>;
using Matrix = std::array<std::array<Poly, 3>, 3>;
using ExactRow = std::array<mpz_class, cols>;
using Rational = mpq_class;
using Expression = std::array<Rational, cols>;
using Parameters = std::array<int, unknowns>;
using Shape = std::array<int, arc_count>;
using Variables = std::array<int, interior_count + 1>;

Int checked_multiply(Int a, Int b) {
    Int result;
    if (__builtin_mul_overflow(a,b,&result)) std::abort();
    return result;
}

void checked_add(Int& sum, Int value) {
    if (__builtin_add_overflow(sum,value,&sum)) std::abort();
}

Poly monomial(Int coefficient, int exponent) {
    Poly result{};
    result[(exponent % order + order) % order] = coefficient;
    return result;
}

Matrix multiply(const Matrix& a, const Matrix& b) {
    Matrix result{};
    for (int row=0; row<3; ++row)
        for (int middle=0; middle<3; ++middle)
            for (int col=0; col<3; ++col)
                for (int i=0; i<order; ++i) {
                    Int coefficient=a[row][middle][i];
                    if (!coefficient) continue;
                    for (int j=0; j<order; ++j)
                        checked_add(result[row][col][(i+j)%order],checked_multiply(coefficient,b[middle][col][j]));
                }
    return result;
}

void accumulate(Matrix& a, const Matrix& b, Int scalar=1) {
    for (int row=0; row<3; ++row)
        for (int col=0; col<3; ++col)
            for (int k=0; k<order; ++k)
                checked_add(a[row][col][k],checked_multiply(scalar,b[row][col][k]));
}

Matrix identity() {
    Matrix result{};
    for (int i=0; i<3; ++i) result[i][i][0]=1;
    return result;
}

Matrix swap() {
    Matrix result{};
    result[0][1][0]=result[1][0][0]=result[2][2][0]=1;
    return result;
}

Matrix turn(bool euler) {
    Matrix result{};
    for (int exponent=-1; exponent<=1; ++exponent) {
        Int scale=euler?exponent:1;
        const int index=(exponent+order)%order;
        result[1][1][index]=-scale;
        result[1][2][index]=-scale;
        result[2][2][index]=scale;
    }
    result[1][2][order-2]=euler?2:-1;
    result[2][1][0]=euler?0:1;
    result[2][1][1]=1;
    result[0][0][0]=euler?0:1;
    return result;
}

Matrix diagonal(int exponent, bool euler) {
    Matrix result{};
    result[0][0]=monomial(euler?-1:1,-exponent);
    result[1][1]=monomial(1,exponent);
    result[2][2][0]=euler?0:1;
    return result;
}

enum class Kind { axis, reflection, diagonal };

struct Factor {
    Matrix value;
    Kind kind;
    int exponent;
    Variables variables;
    int sign;
};

struct Arc {
    std::vector<int> inner;
    std::vector<int> variables;
    int phase;
};

std::array<Arc,arc_count> describe(const Shape& shape) {
    std::array<Arc,arc_count> arcs;
    int internal=0;
    for (int i=0;i<arc_count;++i) {
        auto& arc=arcs[i];
        arc.phase=i>1?i+interior_count-2:-1;
        for (int j=0;j<shape[i];++j) {
            arc.inner.push_back(internal);
            arc.variables.push_back(internal++);
        }
        if (arc.phase>=0) arc.variables.push_back(arc.phase);
    }
    if (internal!=interior_count) std::abort();
    return arcs;
}

std::vector<Factor> arc_factors(const Arc& arc,const Parameters& profile) {
    std::vector<Factor> word;
    Variables no_variables;
    no_variables.fill(-1);
    const Factor reflection{turn(false),Kind::reflection,0,no_variables,0};
    const Factor swap_factor{swap(),Kind::axis,0,no_variables,0};
    auto single = [&](int parameter) {
        int exponent=profile[parameter];
        Variables variable_list = no_variables;
        variable_list[0] = parameter;
        word.push_back({diagonal(exponent,false),Kind::diagonal,exponent,variable_list,1});
    };
    if (arc.phase>=0) single(arc.phase);
    word.push_back(reflection);
    for (int variable:arc.inner) {
        single(variable);
        word.push_back(reflection);
    }
    int tail=0;
    Variables variable_list = no_variables;
    for (std::size_t i=0;i<arc.variables.size();++i) {
        variable_list[i]=arc.variables[i];
        tail-=profile[arc.variables[i]];
    }
    word.push_back({diagonal(tail,false),Kind::diagonal,tail,variable_list,-1});
    word.push_back(swap_factor);
    return word;
}

std::vector<Factor> factors(const Shape& shape,const Parameters& profile) {
    std::vector<Factor> word;
    for (const Arc& arc:describe(shape)) {
        auto factors=arc_factors(arc,profile);
        word.insert(word.end(),factors.begin(),factors.end());
    }
    return word;
}

struct ArcJet {
    Matrix value;
    std::array<Matrix,cols> derivative;
};

ArcJet product_jet(const std::vector<Factor>& word) {
    std::vector<Matrix> prefix(word.size()+1),suffix(word.size()+1);
    prefix[0]=identity();
    suffix.back()=identity();
    for (std::size_t i=0;i<word.size();++i)
        prefix[i+1]=multiply(prefix[i],word[i].value);
    for (int i=word.size()-1;i>=0;--i)
        suffix[i]=multiply(word[i].value,suffix[i+1]);
    const Matrix Tprime=turn(true);
    ArcJet result{prefix.back(),{}};
    for (std::size_t i=0;i<word.size();++i) {
        const Factor& factor=word[i];
        if (factor.kind==Kind::axis) continue;
        Matrix partial=factor.kind==Kind::reflection?Tprime:diagonal(factor.exponent,true);
        Matrix composed=multiply(multiply(prefix[i],partial),suffix[i+1]);
        if (factor.kind==Kind::reflection) {
            accumulate(result.derivative[unknowns],composed);
        } else {
            for (int parameter : factor.variables)
                if (parameter>=0) accumulate(result.derivative[parameter],composed,factor.sign);
        }
    }
    return result;
}

std::array<std::vector<ArcJet>,arc_count> cache(const std::array<Arc,arc_count>& arcs) {
    std::array<std::vector<ArcJet>,arc_count> result;
    for (int i=0;i<arc_count;++i) {
        int count=1;
        for (std::size_t j=0;j<arcs[i].variables.size();++j) count*=order;
        for (int choice=0;choice<count;++choice) {
            Parameters parameters{};
            int encoded=choice;
            for (auto j=arcs[i].variables.rbegin();j!=arcs[i].variables.rend();++j) {
                parameters[*j]=encoded%order;
                encoded/=order;
            }
            result[i].push_back(product_jet(arc_factors(arcs[i],parameters)));
        }
    }
    return result;
}

bool zero(const Expression& expr) {
    for (const auto& coefficient:expr) if (coefficient!=0) return false;
    return true;
}

// The even tail has specialized T-type parity, so check its plane
// projection directly instead of using the S-type odd-coordinate argument.
bool tail_has_plane_projection(const std::array<Arc,arc_count>& arcs,int anchor) {
    Int x=1,y=0,z=0;
    for (int j=arc_count-1;j>=1;--j) {
        std::swap(x,y);  // Each turn ends in S.
        if ((arcs[(anchor+j)%arc_count].inner.size()+1)%2) {
            const Int new_y=-3*y-4*z;
            z=2*y+3*z;
            y=new_y;
        }
    }
    std::swap(x,y);  // The leftmost S in the tail.
    return y!=0 || z!=0;
}

bool palindromic_tail(const std::array<Arc,arc_count>& arcs,const std::array<Expression,unknowns>& solution) {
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
            Expression phases{};
            if (left.phase>=0) phases=solution[left.phase];
            if (right.phase>=0)
                for (int k=0;k<cols;++k) phases[k]-=solution[right.phase][k];
            for (int i:left.inner)
                for (int k=0;k<cols;++k) phases[k]+=solution[i][k];
            if (!zero(phases)) {
                palindrome=false;
                break;
            }
            for (std::size_t m=0;m<left.inner.size();++m) {
                Expression pair=solution[left.inner[m]];
                for (int k=0;k<cols;++k) pair[k]+=solution[right.inner[right.inner.size()-1-m]][k];
                if (!zero(pair)) palindrome=false;
            }
        }
        if (palindrome) return true;
    }
    return false;
}

template <std::size_t width>
void content_reduce(std::array<mpz_class, width>& row, std::size_t from) {
    mpz_class divisor;
    for (std::size_t k=from;k<width;++k) {
        mpz_gcd(divisor.get_mpz_t(),divisor.get_mpz_t(),row[k].get_mpz_t());
        if (divisor==1) return;
    }
    if (divisor>1) for (std::size_t k=from;k<width;++k) row[k]/=divisor;
}
