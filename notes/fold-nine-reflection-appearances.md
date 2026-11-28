# Excluding nine appearances of a reflection color

Take a cyclically reduced odd reflection word of length greater than
one with exactly nine appearances of a chosen color \(T\). Its odd-gap
count is even. Zero and two gaps are eliminated by the plane argument,
and the [four-gap](fold-four-reflection-gaps.md) and
[six-gap](fold-six-reflection-gaps.md) exclusions treat the next two
counts. The remaining case has eight odd gaps and one even gap.
The checked Nielsen changes used in the preceding arguments allow
any color to be chosen.

Rotate so the sole even gap is inside the first arc. The even-gap
line normalization applies to any candidate involution and gives
first-line character one on each arc. With \(z=-t\), put
\(A=\operatorname{diag}(z^{-1},z,1)\) and write the product as
\(G=K_0S\cdots K_7S\), where
\[
 K_0=A^{a_0}T A^mT A^{-m-a_0},\qquad
 K_i=A^{a_i}T A^{-a_i}\quad(1\le i\le7).
\]
The interior exponent \(m\) is nonzero because the even gap is
nonempty.

There are two phase changes that preserve the candidate condition.
The alternating line gauge adds \((-1)^i v\) to \(a_i\), leaving the
first-line characters one. It conjugates the product because it inserts
inverse frame changes at the boundaries. Conjugating every arc by
\(\operatorname{diag}(z^c,z^c,1)\), which commutes with \(S\), adds
\(c\) to every \(a_i\). This matches conjugation by \(A^c\) on the
plane and leaves the first-line character unchanged. Take
\(v=(a_1-a_0)/2\) and \(c=-(a_0+a_1)/2\) in the half-power ring.
The resulting phases are \(a_i-a_0\) for even \(i\) and \(a_i-a_1\)
for odd \(i\). They are all integers and \(a_0=a_1=0\) in the new
notation. Both changes are isometries, with the Laurent involution
inverting the half-power. The final matrix is again integral Laurent
in \(z\).

## Complete phase screen

A candidate satisfies \(\operatorname{tr}(G)=1\) and
\(JG=\overline G^{\,\mathsf T}J\) by the half-turn criterion.
Specialize \(z\) to \(404345829\) in \(\mathbb F_{950000063}\).
The exhaustive phase screen checks the prime and the exact order
eleven of this value. It tests all \(11^7=19{,}487{,}171\) residue
tuples \((m,a_2,\ldots,a_7)\) using the displayed matrix product.
Every trace-one residue has
\[
 m\equiv0,\qquad a_2\equiv a_6,\qquad
 a_3\equiv a_5,\qquad a_7\equiv0 \pmod {11}.
\]
The screen finds precisely 1,331 such tuples, with \(a_2,a_3,a_4\)
free. In particular it has treated interior exponents divisible by
eleven through their necessary residue conditions, while their
actual values may still be arbitrary nonzero integers.

## First logarithmic derivatives

Use the same product over \(\mathbb Z[z,z^{-1}]\). Each entry of
\(\operatorname{tr}(G)-1\) or \(JG-\overline G^{\,\mathsf T}J\)
is a finite sum of terms \(Cz^{e}\), where \(C\) is an integer
and the exponent \(e\) is an integral affine form in
\((m,a_2,\ldots,a_7)\). Their logarithmic derivative
\(z\,d/dz\) is the sum of \(Ce z^e\). In this derivative the
affine factor \(e\) uses the actual exponents, not just their
residues.

For every surviving residue tuple, evaluate these equations at a
formal primitive eleventh root \(\zeta\) in characteristic zero.
The residue of each \(e\) determines \(\zeta^e\). The only rational
linear relation among \(1,\zeta,\ldots,\zeta^{10}\) is their sum
being zero, by the eleventh cyclotomic polynomial. Subtract the
coefficient at degree ten from the other ten coefficients to express
each vanishing derivative as rational linear equations in the
actual exponents. The checker constructs the Laurent products
directly and performs rational row reduction for every residue
tuple. Each system forces \(m=0\).

This contradicts reducedness. The proof imposes no bounds on the
outer phases or on the interior exponent. It uses exact finite-field
enumeration and exact rational arithmetic outside Lean.

Run the replays from the repository root.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  notes/fold-nine-reflection-appearances/check_residues.cpp -o /tmp/burau4-nine-residues
/tmp/burau4-nine-residues
python3 notes/fold-nine-reflection-appearances/check_jets.py
```
