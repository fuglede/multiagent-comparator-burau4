# Twelve appearances with eleven odd reflection gaps

A cyclically reduced odd reflection word with exactly twelve
appearances of a chosen color and eleven odd gaps around that
color cannot have Burau image squaring to the identity. There
is no bound on the lengths of its gaps.

Use the [ten-appearance normalization](fold-ten-appearance-nine-gaps.md)
with \(z=-t\), \(A=US=\operatorname{diag}(z^{-1},z,1)\), and
\(S\) the swap of the first two coordinates. The chosen color
can be \(T\) by Nielsen kernel invariance. Cutting at the odd
gaps produces exactly one arc with two \(T\)'s. Rotate it to
the front. The odd-cycle character normalization and the common
diagonal shift fixing the initial phase of this arc give
\[
G=(T A^m T A^{-m} S)\prod_{j=1}^{10}(A^{a_j}T A^{-a_j}S),
\qquad m\ne0.
\]
The exponents \(m,a_1,\ldots,a_{10}\) are integers. The even
gap is nonempty, so its interior exponent \(m\) is nonzero.
If \(G^2=I\), its trace is one by the half-turn criterion.

## The order-seven screen

Specialize \(z\) to \(144787528\) in \(\mathbb F_{999999883}\).
The field replay checks primality and the exact order seven
of this parameter. It enumerates all
\(7^{11}=1{,}977{,}326{,}743\) tuples \((m,a_1,\ldots,a_{10})\)
modulo seven. The ten single arcs are split into two blocks
of five, and the trace of the complete product is computed
by a matrix pairing. It also checks the square of every
trace-one match. The result is 18,601 profiles, with 17,983
having zero interior residue and 103 for each of the six
nonzero interior residues.

The field computations use signed 64-bit arithmetic. Each matrix
entry sums three products of residues, and the trace pairing sums
nine. The bound \(9(999999883-1)^2<2^{63}\) applies to both.

## Exact first and second derivatives

The derivative equations are in the cyclic coefficient ring
\(\mathbb Q[z,z^{-1}]/(z^7-1)\).
At a fixed residue profile, a monomial matrix uses the
given residues for evaluation. Apply the Euler derivative
\(z\,d/dz\) to the original Laurent product before passing to
this quotient. The exponent multipliers in the derivative
are the actual integers \(m,a_1,\ldots,a_{10}\).
With \(D=\operatorname{diag}(-1,1,0)\), a factor \(A^e\)
contributes \(eDA^e\) to the first derivative and
\(e^2D^2A^e\) to the second. The \(T\) derivative factors
come from its fixed Laurent entries. The derivatives of \(S\)
vanish. If \(G^2=I\), all seven coefficient slots in each
entry of the zeroth, first and second derivatives vanish.

The first replay computes \(G'\) by inserting each factor
derivative between its prefix and suffix, then obtains
\((G^2)'=G'G+GG'\). The first derivative equation is affine
in the eleven actual exponents. Integral row operations give
the rational affine solution space. There is no solution
at 1,790 profiles, and another 16,806 profiles force the
actual \(m=0\). Five profiles remain. One has all residues
zero, and each of the other four fixes \(m=14\) or \(m=-14\).

At each of the five profiles, substitute the affine first
solution into the factor derivatives. The second replay
checks the substituted first derivative and uses the product
rule to compute
\[
 (G^2)''=G''G+2G'G'+GG''.
\]
The coefficients are polynomials of degree at most two in
the remaining free parameters. Write each row in the common
basis of constant, linear and quadratic monomials. For the
four profiles with fixed nonzero \(m\), the rational span
of the rows contains the substituted \(m^2\). For the
all-zero residue profile, the first derivative gives
\(m=a_4-a_7\) and the second-derivative row space contains
\(a_7-a_4\), tested as the substituted linear polynomial
\(m\) up to sign. Thus every profile requires \(m=0\).
This contradicts the nonempty even gap.

The matrix coefficient operations and multiplication of
affine coefficients check overflow. The rational row
operations use arbitrary-precision integers. In the
quadratic span check, the constant \(1\) is treated as
one of the affine coordinates, so single products of
coordinates cover all three degrees.

## Replay and scope

From the repository root run

    bash notes/fold-twelve-appearance-eleven-gaps/replay.sh

The replay uses C++20 and the GMP development libraries.
The reduction and the derivative constraints are paper
deductions supported by exact external arithmetic. Twelve
appearances with nine or seven odd gaps have more interior
powers and remain separate cases.
