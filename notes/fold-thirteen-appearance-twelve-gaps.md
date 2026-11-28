# Thirteen appearances with twelve odd reflection gaps

A cyclically reduced odd reflection word with thirteen
appearances of a chosen color and twelve odd gaps around that
color cannot have Burau image squaring to identity. Every gap
length is unrestricted.

Use the integral reflection frame of the
[eleven-appearance case](fold-eleven-appearance-ten-gaps.md),
with \(z=-t\), \(A=US=\operatorname{diag}(z^{-1},z,1)\), and
\(S\) the swap of the first two coordinates. The Nielsen color
changes let \(T\) serve as the chosen reflection. Cutting at
the odd gaps puts the unique even gap in the one double arc.
Its interior exponent \(m\) is nonzero. Rotate to put that
arc first, and use the character-one normalization for an
even number of arcs.

The same alternating diagonal shift as in the eleven-appearance
proof gives \(a_0=a_1=0\). Explicitly, after the character-one
normalization let
\[
 C_0=\operatorname{diag}(z^{-a_1},z^{-a_0},1),\qquad C_{i+1}=SC_iS.
\]
Replacing \(K_iS\) by \(C_iK_iS C_{i+1}^{-1}\) conjugates the
whole product since \(C_{12}=C_0\). Its plane blocks change
their exterior starts by \(-a_0\) on the even positions and
by \(-a_1\) on the odd positions. All phases stay integral.
Renaming the phases, the complete product is
\[
 G=(T A^m T A^{-m}S)(TS)\prod_{j=2}^{11}(A^{a_j}T A^{-a_j}S).
\]
Its free exponent parameters are the interior \(m\) and ten
exterior phases. The determinant is minus one, and an identity
square requires trace one by the half-turn criterion.

## Field reduction

Specialize \(z\) to \(40942994\) in \(\mathbb F_{999999761}\).
The replay verifies primality of the modulus and that the root
has exact order five. It puts both fixed turns in the first
prefix and splits the other ten turns into two blocks of five.
Every residue value of \(m\) and both blocks' phase tuples
is covered, including zero interior residue. The trace pairing
tests all \(5^{11}=48{,}828{,}125\) tuples. The replay checks the
square for each trace-one match.

There are 10,045 candidates, with \(7{,}245,704,696,696,704\)
for the five interior residues in order. Nine products of
normalized residues fit in a signed 64-bit integer, since
\(9(999999761-1)^2<2^{63}\).

## Exact Euler derivatives

At each profile, evaluate the Euler derivatives of \(G^2\)
in the cyclic ring \(\mathbb Q[z,z^{-1}]/(z^5-1)\).
Differentiate the original Laurent factors before reducing
exponents in the quotient. With \(\mathcal D=z\,d/dz\) and
\(D=\operatorname{diag}(-1,1,0)\), the derivative factors for
\(A^e\) are \(e^nD^nA^e\). The multipliers \(e\) are actual
integer exponents. The matrix factors \(A^e\) already in the
quotient use their known residues. For \(T\), differentiate the
fixed Laurent entries. For \(S\), the derivative is zero.
If \(G^2=I\), every coefficient of each derivative must vanish
in the quotient, which retains all five coefficient slots.

The first derivative produces an affine rational system in
the eleven exponents. The replay discards contradictions,
forced zero interiors, and fixed exponents with impossible
residues. There are 515 profiles with possible nonzero
actual interior after this pass. It also has the inverse-paired
tail criterion as a separate exclusion test. In such a profile
the exact mirror phase equalities give \(G=K_0 V\) with
\(V^2=I\), so \(G^2=I\) would imply \(K_0 V K_0=V\). Applying
this equality to \(e_1\) shows that \(K_0\) fixes \(V e_1\).
At \(z=1\), the tail specializes to \(S(ST)^{-11}\), with
\[
 S(ST)^{-11}e_1=(-143,-120,132)^{\mathsf T}.
\]
For example, \(N=ST-I\) at this value satisfies \(N^3=0\),
\(Ne_1=(-1,1,0)^{\mathsf T}\), and
\(N^2e_1=(-2,-2,2)^{\mathsf T}\), giving the column by
the binomial formula. Thus \(V e_1\) projects nontrivially to
the anisotropic plane. Its determinant-one plane stabilizer
is trivial. The double arc cannot be identity in the
[faithful plane subgroup](fold-four-reflection-gaps.md),
because its interior \(m\) is nonzero.

Substituting the exact affine solutions into the second
derivative gives rational quadratic coefficient equations.
Their row span can give a contradiction, or force the interior
\(m\) or its square to vanish. Eight profiles remain after
the direct quadratic tests. Linear consequences follow by
checking which affine forms \(L\) have \(m L\) in the row
span. Since \(m\ne0\), every such \(L\) vanishes. Substituting
these consequences excludes four more profiles by affine
contradiction.

For each of the four remaining profiles, use the third
derivative and all previous derivatives in the same cyclic
ring. The product rule is the binomial Leibniz formula
for the iterates of \(\mathcal D\). Substituting the exact
affine solutions gives polynomial equations of degree at
most three. Take their rational row span together with
monomial multiples of the equations of total degree at
most three, and extract linear consequences using the
known nonzero interior. The replay certifies the constant
one in the resulting row span in each case. Therefore no
original residue profile can give an involution with
nonzero \(m\).

## Replay and scope

From the repository root run

    python3 -B notes/fold-thirteen-appearance-twelve-gaps/replay.py

The replay uses C++20 and GMP development libraries.
Derivative coefficient arithmetic checks overflow, and all
row operations use GMP integers or Python fractions. The
normalization and derivative reductions are paper deductions
with exact external checks. Thirteen appearances with ten
or eight odd gaps have more interiors and remain separate.
