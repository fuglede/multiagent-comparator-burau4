# Seven odd gaps with ten appearances and unit internal powers

Take a cyclically reduced odd reflection word, with exactly seven odd gaps for
a chosen color \(T\) and exactly ten appearances of that color. Cut at the odd
gaps and write the product as \(K_0S\dots K_6S\), as in the [five-gap
normalization](fold-five-reflection-gaps.md). Each \(K_i\) contains at least
one \(T\). This note treats the class where every intervening interior
\(A\)-exponent is \(1\) or \(-1\). There are exactly three such exponents in
total, since \(K_i\) with \(r_i\) copies of \(T\) has \(r_i-1\) interior
exponents.

The odd cycle equations \(v_i+v_{i+1}=\ell_i\) have a half-integral solution.
Conjugate the turns as \(A^{v_i}K_i S A^{-v_{i+1}}\) in the half-power
extension. The transformed arcs have first-line character one. Every exterior
power has the same fractional part and all internal powers are unchanged.
There is a further conjugation using \(D=\operatorname{diag}(z^c,z^c,1)\) for
\(z=-t\). It commutes with \(S\), and on each normalized \(K_i\) acts by the
same plane conjugation as \(A^c\). Consequently it adds \(c\) to every initial
exponent and subtracts \(c\) from every terminal exponent. Take \(c\) to be
the negative of the first initial exponent. The first initial exponent is then
zero, and every exterior exponent is integral. Matrix identity of the square
and Laurent trace survive both conjugations.

The resulting turns are determined by the distribution of the three interior
exponents, their signs, and six free initial exponents. Each terminal exponent
is the negative sum of the other exponents of its own arc. There are
\(\binom96=84\) weak compositions of three into seven arc slots. Cyclic
rotation preserves trace. The nontrivial rotations have no fixed composition,
because seven is prime and a constant composition cannot sum to three. Thus
there are 12 count profiles, each with 8 ordered sign patterns. For each of
the 96 profiles the C++ replay computes the trace at a finite field
specialization for every residue of the six remaining initial exponents. The
residue order is the exact multiplicative order of \(z\), verified alongside
primality using exact integer arithmetic.

An identity square of the original odd product forces trace one. Its
determinant is minus one. The preserved nonzero vector at \(t=-1\) rules out
the negative identity, so there is one negative eigenvalue. In particular, a
trace-one Laurent product gives trace one in every field specialization after
the integral gauge. Therefore if even one field excludes a whole signed
profile, it excludes that profile for all integer initial exponents.

At \((p,z)=(950000017,195558816)\), order seven, the replay tests 11,294,304
phase choices and finds eight survivors. All are in count profile `0000003`,
with sign masks 1–6. At \((p,z)=(950000063,404345829)\), order eleven, it
tests 170,069,856 choices and finds four survivors. They are in the same count
profile with sign masks 0 or 7. The survivor profile sets are disjoint, so the
two exact finite fields exclude every profile in the stated
unbounded-outer-exponent class. This conclusion leaves cases with an interior
exponent of magnitude at least two open.

Run from the repository root.

```sh
set -eu
source=notes/fold-seven-ten-unit-powers
replay_dir=$(mktemp -d /tmp/burau-seven-ten-unit.XXXXXX)
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
    "$source/exact_ten_unit_powers.cpp" -o "$replay_dir/exact_ten_unit_powers"
cp "$source/verify_exact_ten.py" "$replay_dir/"
(
  cd "$replay_dir"
  ./exact_ten_unit_powers 950000017 195558816 7 > exact-ten-unit-order7.log
  ./exact_ten_unit_powers 950000063 404345829 11 > exact-ten-unit-order11.log
  python3 -B verify_exact_ten.py
)
```

The verifier independently enumerates the 96 profile labels, checks each
reported count, and calibrates the fast trace contraction against direct
7-term products on all 69,984 phase choices at order three. This is a paper
reduction and external exact arithmetic.
