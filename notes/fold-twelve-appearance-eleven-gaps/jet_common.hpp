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

constexpr int order = 7;
constexpr int unknowns = 11;
constexpr int cols = unknowns + 1;
using Int = std::int64_t;
using Poly = std::array<Int, order>;
using Matrix = std::array<std::array<Poly, 3>, 3>;
using ExactRow = std::array<mpz_class, cols>;
using Rational = mpq_class;
using Expression = std::array<Rational, cols>;
using Parameters = std::array<int, unknowns>;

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
    int parameter;
    int sign;
};

// The first arc is T A^m T A^(-m) S. The other ten are conjugates
// of T followed by S. Parameter zero is m and parameters 1..10 are phases.
std::vector<Factor> factors(const Parameters& profile) {
    const Matrix T = turn(false), S = swap();
    std::vector<Factor> word;
    auto append_diagonal = [&](int parameter, int sign) {
        const int exponent = sign * profile[parameter];
        word.push_back({diagonal(exponent, false), Kind::diagonal, exponent, parameter, sign});
    };
    const Factor reflection{T, Kind::reflection, 0, -1, 0};
    const Factor swap_factor{S, Kind::axis, 0, -1, 0};

    word.push_back(reflection);
    append_diagonal(0, 1);
    word.push_back(reflection);
    append_diagonal(0, -1);
    word.push_back(swap_factor);
    for (int arc = 1; arc <= 10; ++arc) {
        append_diagonal(arc, 1);
        word.push_back(reflection);
        append_diagonal(arc, -1);
        word.push_back(swap_factor);
    }
    return word;
}

template <std::size_t width>
void reduce_content(std::array<mpz_class, width>& row, std::size_t from) {
    mpz_class divisor;
    for (std::size_t i = from; i < width; ++i) {
        mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), row[i].get_mpz_t());
        if (divisor == 1) return;
    }
    if (divisor > 1)
        for (std::size_t i = from; i < width; ++i) row[i] /= divisor;
}
