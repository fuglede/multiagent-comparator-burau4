# Excluding eight appearances of a reflection color

Let \(G\) be the matrix of a cyclically reduced odd reflection word of
length greater than one. Suppose a chosen color \(T\) occurs exactly
eight times. The possible odd-gap counts are \(1,3,5,7\) since the
total length is odd. The one-gap plane argument and the
[three-gap](fold-three-reflection-gaps.md) and
[five-gap](fold-five-reflection-gaps.md) exclusions cover the first
three counts. The proof below treats seven odd gaps, with no bound on
their lengths. The Nielsen color changes used in the earlier proofs
let any color serve as \(T\).

## Normalize the seven turns

Rotate to start with the arc containing the only even gap. The turns
then have the form below, with \(B_i=K_iS\), \(z=-t\), and
\(A=\operatorname{diag}(z^{-1},z,1)\).
\[
 K_0=A^{a_0}TA^mTA^{-m-a_0},\qquad
 K_i=A^{a_i}TA^{-a_i}\quad(1\le i\le6).
\]
Here \(m\ne0\) since the even gap is nonempty. To obtain this form,
solve the cyclic equations \(v_i+v_{i+1}=\ell_i\) for the original
first-line characters \(z^{\ell_i}\). Their unique solution is
half-integral and all \(v_i\) have the same fractional part. Changing
frames at the boundaries sets the first-line characters of the
arcs to \(1\). Conjugating all the arcs by a common
\(\operatorname{diag}(1,1,z^c)\), which commutes with \(S\), shifts
their initial \(A\)-powers by \(-c\) and their terminal ones by \(c\).
Take \(c=a_0\). This makes \(a_0=0\) and every \(a_i\) integral, even
if the intermediate matrices required a square root of \(z\).

Assume \(G^2=I\). It then has trace one and a primitive negative
axis of norm two, by the [half-turn reduction](fold-half-turn-trace.md).
The changes of frame preserve the form and multiply coordinates by
unit monomials in the half-power ring. After the common shift, one
additional common unit monomial on the axis makes every coordinate
integral in \(z\) again. Indeed the two first coordinates share the
fractional parity of the \(v_i\), and the shift on the third coordinate
has that same parity. This leaves the axis norm unchanged.

## Unit interior powers

For \(m=1\) or \(m=-1\) specialize \(z\) to \(404345829\) in
\(\mathbb F_{950000063}\). The specialization has exact order eleven.
Since the normalized exterior powers are all integers and \(a_0=0\),
there are just \(11^6\) exterior phase tuples to test in each sign.
The trace-one condition must survive specialization. The exact field
replay verifies the prime and order and checks all 3,543,122 tuples.
None has trace one.

## Larger interior powers

The leading and next coefficient formulas of the six-gap support
argument apply to these seven turns. For a single-\(T\) arc the
heights \((H_i,L_i)\) are \((1,1)\), both interior sign counts are
even, and the next coefficient relative to the outer coefficient
is \(1\). For the double arc with \(|m|\ge2\), its heights are
\((2,2+m)\) when \(m>0\) and \((2-m,2)\) when \(m<0\).
Its corresponding positive or negative interior count is odd and
the other count is zero. Its relative next coefficient is \(2\).
The exact support generator sums the signed coefficients at the
two outer degrees of every diagonal and upper off-diagonal entry.
When both vanish it permits arbitrarily deep cancellation.

Let \(G_i=B_iG_{i+1}B_i^{-1}\) be the cyclic rotations and transport
their norm-two negative axes as \(w_i=(x_i,x_{i-1},y_i)\), applying
\(B_i^{-1}\) at each step. The relation of the first two coordinates
comes from the row \((0,1,0)\) of \(B_i\). At the end of the cycle
the vector changes sign, which has no effect on its endpoints. The
rank-one identity gives
\[
 D_i=1-(G_i)_{11}=N(x_i),\qquad (G_i)_{12}=-x_i\bar x_{i-1},
 \qquad D_i+D_{i-1}+sN(y_i)=2 .
\]
Both \(D_i(-1)\) and \(D_i(\mathrm i)\) are \(1\) in the \(z\)
coordinate. At \(z=-1\) the first two coordinates are swapped and
\(y_i(-1)=0\). At \(z=\mathrm i\), the plane entry
\(s(1+z^{-1})\) vanishes, and the first two rows of each turn act
as a phased swap on the first two coordinates. An odd number of
turns gives zero first diagonal entry. In particular \(x_i\ne0\)
and \(E_i=\deg D_i=\operatorname{span}(x_i)\). If \(E_i=0\), the
diagonal of \(G_i\) in question is zero, and both tracked coefficients
must vanish.

If \(y_i=0\), the constant term of \(N(x_i)+N(x_{i-1})=2\) is the
sum of the squares of the coefficients of two nonzero Laurent
polynomials. Each is a unit monomial, so \(E_i=E_{i-1}=0\).
Conversely these two zero heights give \(D_i=D_{i-1}=1\), hence
\(y_i=0\). For a nonzero \(y_i\), its span is at least one because
it vanishes at \(z=-1\). It is at most
\(\max(E_i,E_{i-1})-1\) by the norm identity, with equality when
the heights differ. The bounds on the endpoints of \((G_i)_{12}\)
also follow exactly from the product \(x_i\bar x_{i-1}\).

The checker compares the endpoints in both directions of
\[
 \binom{x_{i-1}}{y_i}
 =\begin{pmatrix}d_i&b_i\\c_i&g_i\end{pmatrix}
 \binom{x_{i+1}}{y_{i+1}},
 \qquad
 \binom{x_{i+1}}{y_{i+1}}
 =\begin{pmatrix}\bar d_i&s\bar c_i\\s^{-1}\bar b_i&\bar g_i\end{pmatrix}
 \binom{x_{i-1}}{y_i}.
\]
A unique outer degree of a two-term sum survives. A tie permits
any smaller degree, including zero polynomial when both ends tie.
The inverse has the same outer degrees on the two off-diagonal
entries and swaps the degrees of \(d_i,g_i\). The model distinguishes
zero third coordinates and never assigns them a polynomial degree.

The remaining low-height rules use only the preceding specializations.
Reciprocity and the two values \(D_i(-1)=D_i(\mathrm i)=1\) forbid
height one. At height two, write \(x_i\) up to a unit Laurent
monomial as \(\alpha+\beta z+\gamma z^2\), with nonzero
\(\alpha,\gamma\). The equations
\((\alpha-\gamma)^2+\beta^2=1\) and
\((\alpha-\beta+\gamma)^2=1\) force
\(\alpha=\beta=\gamma=\pm1\). Thus \((G_i)_{11}\) has top and
next coefficients \(-1,-2\), and its value at \(z=1\) is \(-8\).
If \(D_i(1)=1\), the norm of \(x_i\) is \(1\) at all fourth
roots of unity. For span at most three this implies the sum of
squares of the coefficients is \(1\) by reducing \(N(x_i)\)
modulo \(z^4-1\). In particular height three is impossible
in this specialization profile. The exact \(z=1\) values of
\(G_i\) come from \(K_0(1)=I\) and \(K_i(1)=T(1)\) for \(i>0\).

These necessary conditions give a linear integer model for each sign,
unbounded in \(|m|\ge2\) and all \(a_i\). Both sign models are
unsatisfiable. Taken with the unit-power replay, this excludes all
odd reflection involutions with eight appearances of a chosen color.

The proof uses exact field arithmetic and external exact SMT, with
the paper reductions above. Use the two replays in
[the task directory](fold-eight-reflection-appearances).

```sh
python3 notes/fold-eight-reflection-appearances/check_large.py
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  notes/fold-eight-reflection-appearances/check_unit.cpp -o /tmp/burau4-eight-unit
/tmp/burau4-eight-unit
```

The Python replay uses the Z3 shared library. Its `--smtlib DIR`
option writes each sign's inputs to an existing directory for an
independent exact solver.
