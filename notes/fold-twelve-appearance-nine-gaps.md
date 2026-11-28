# Twelve appearances with nine odd reflection gaps

A cyclically reduced odd reflection word with twelve appearances of
a chosen color and nine odd gaps around that color cannot have Burau
image squaring to identity. Every gap length is unrestricted.

Use the [integral reflection frame and odd-cycle normalization](fold-ten-appearance-nine-gaps.md).
After a Nielsen color change, the chosen color is \(T\).
Write \(z=-t\), \(A=US=\operatorname{diag}(z^{-1},z,1)\), and
\(B_i=K_iS\), where \(S\) swaps the first two coordinates.
Cutting at the nine odd gaps gives the product \(G=B_0\cdots B_8\).
There are three nonempty even gaps, giving three nonzero interior
exponents \(m_0,m_1,m_2\) in chronological order.

The half-integral boundary normalization sets each first-line
character to one. A common diagonal shift then sets the initial
exterior phase \(a_0=0\) and makes all other exterior phases integral.
An arc with initial phase \(a_i\) and interior exponents
\(m_{i,1},\ldots,m_{i,r_i}\) has the form
\[
 K_i=A^{a_i}T A^{m_{i,1}}T\cdots A^{m_{i,r_i}}T
          A^{-a_i-\sum_j m_{i,j}}.
\]
The eleven actual exponent variables are the three interiors and
the eight exterior phases \(a_1,\ldots,a_8\).

The shape is the nine-tuple of interior counts \(r_i\) with sum three.
Cyclic rotation preserves the identity test. Inversion reverses the
shape, because rotating the initial \(S\) in
\(G^{-1}=S K_8^{-1}\cdots S K_0^{-1}\) to the end gives arcs in
reverse order. Their interior powers are negated and reversed
within each arc, so their counts and nonzero condition are preserved.
The replay takes the lexicographic maximum over rotations and
reversal of each count tuple. There are twelve representatives.

## Residue and derivative checks

At \(z=144787528\) in the prime field of size 999999883 the
parameter has exact order seven. The replay verifies the prime
and order. Each shape has \(7^{11}=1{,}977{,}326{,}743\)
residue tuples, including every profile with zero interior
residues. It enumerates the two blocks on opposite sides
of an arc boundary, independently covering all variables
of each block. The exact trace-one and square tests apply to
their matrix product. Both tests are necessary by the half-turn
criterion. Using a split at an arc boundary changes the evaluation
order and leaves the set of tested tuples unchanged.

For a fixed profile, compute Euler derivatives of \(G^2\) in
\(\mathbb Q[z,z^{-1}]/(z^7-1)\).
Apply \(z\,d/dz\) before reducing any exponent. Monomial matrix values
use the residues, but the exponent multipliers are the
actual exponents. The \(n\)-th derivative of \(A^e\) is
\(e^nD^nA^e\) with \(D=\operatorname{diag}(-1,1,0)\).
Derivatives of \(T\) use the original Laurent entries, and
\(S\) is constant. If \(G^2=I\), all seven coefficient
slots of its first and higher derivatives vanish in this
quotient. These equations include the \(z=1\) information
as well as the primitive seventh roots.

The first derivative gives an affine system. The replay
precomputes each arc's matrix and derivative factors for its
local residues, then inserts them between the appropriate
prefixes and suffixes. Exact rational elimination discards
inconsistent systems, fixed exponents with impossible
residues, and any system forcing an actual interior exponent
zero. For the remaining systems the replay substitutes
the full affine solution into the second derivative.
The product rule uses \(G''G+2G'G'+GG''\).
When its rational coefficient row span contains a nonzero
constant, an interior exponent, or a product of interior
exponents, the profile is excluded. The replay also extracts
linear consequences by testing which affine forms multiplied
by a required nonzero interior belong to the row span.

### Inverse-paired tails

A further test applies whenever the affine equations force
the arcs outside some determinant-one arc to pair with
their inverses. Rotate to take that arc as \(K_0\). Matching
\(K_{9-i}=K_i^{-1}\) requires the interior powers to be
reversed and negated and the opposite initial phase to equal
\(a_i+\sum_j m_{i,j}\). These are linear equations.
The same test applies after deriving linear consequences
from second derivatives.

When all four pairs match, \(V=S K_1S\cdots K_8S\) satisfies
\(V^2=I\). If \(G=K_0V\) squares to identity then
\(K_0 V K_0=V\). Since \(K_0\) fixes \(e_1\), it also fixes
\(V e_1\). At \(z=1\) all \(A\)-powers are identity.
There \(V\) is an odd word in the involutions \(S,T\),
with odd \(S\) count and even \(T\) count. Cancelling
adjacent equal letters and conjugating by endpoints shows
that it is conjugate to \(S\). The norm-two axis
\((1,-1,0)^{\mathsf T}\) of \(S\) has both first coordinates
odd, and specialization of \(S,T\) preserves this parity.
Thus the second coordinate of \(V e_1\) is nonzero at \(z=1\).
Over the Laurent fraction field its projection to the
plane spanned by \(e_2,e_3\) is nonzero.

The plane in this frame is anisotropic. An isotropic Laurent
vector could be divided by its common vanishing power at
\(t=1\) and evaluated in the positive definite plane there.
A determinant-one plane isometry fixing a nonzero vector
therefore acts as identity on both that line and its orthogonal
line. This makes \(K_0=I\).
But a determinant-one arc here contains an even number
of \(T\)'s. In the
[faithful plane subgroup](fold-four-reflection-gaps.md),
it is a reduced word on \(A,C\) with \(C=T A^{-1}T\).
All interior powers are nonzero and at least one \(C\)
syllable is present. Hence \(K_0\) is nonidentity,
a contradiction.

### Counts through the first two derivatives

| Shape | Field survivors | After first derivative and tail test | Residual after second derivative |
| --- | ---: | ---: | ---: |
| 300000000 | 33,901 | 0 | 0 |
| 210000000 | 34,657 | 0 | 0 |
| 201000000 | 33,649 | 0 | 0 |
| 200100000 | 33,397 | 2 | 0 |
| 200010000 | 33,433 | 0 | 0 |
| 111000000 | 48,727 | 349 | 0 |
| 110100000 | 47,215 | 0 | 0 |
| 110010000 | 47,251 | 0 | 0 |
| 110001000 | 61,621 | 0 | 0 |
| 101010000 | 60,061 | 95 | 3 |
| 101001000 | 74,431 | 0 | 0 |
| 100100100 | 103,243 | 19 | 13 |

Shape 300000000 uses the tail argument for 2,401 profiles.
The exact affine system implies all four mirror phase
equalities there, despite the unbounded variation of the
three interior exponents.

## The two residual shapes

In shape 101010000, the three residual parameterizations
are affine. One has four free variables and the other two
have one each. Recheck only these reduced parameterizations
at a parameter of order eleven. The exact field test at
\(z=404345829\) in \(\mathbb F_{950000063}\) enumerates
\(11^4+2\cdot11\) profiles and retains 2,543.
Keep the affine equations from the order-seven stage as
priors in the exact first-derivative systems modulo
\(z^{11}-1\). There are 121 profiles left with the
possibility of nonzero interiors. The second derivative
forces a product of two interiors to vanish at each.
The second field scan uses only the reduced affine families.

In shape 100100100, compute the third Euler derivative
modulo \(z^7-1\) for each of the thirteen remaining
parameterizations. Keep orders zero, one and two as well.
The calculation uses the binomial product rule
\[
 \mathcal D^n(PQ)=\sum_{j=0}^n \binom nj
          \mathcal D^j(P)\mathcal D^{n-j}(Q).
\]
Use the rational row span of the resulting polynomials
and their monomial multiples of degree at most three.
The linear consequences come from testing products \(L\),
\(m_i L\), and \(m_i m_j L\) for affine forms \(L\).
If the product lies in the row span then \(L=0\), since
every \(m_i\) is nonzero. Extract these linear equations
by taking the kernel of the corresponding quotient matrix
and substitute them before repeating.
For each residual profile the resulting row span contains
the substituted polynomial \(m_0m_1m_2\). This contradicts
the nonempty even gaps. Twelve of the thirteen profiles
already have the product in the initial degree-three span.

## Replay and scope

From the repository root run

    python3 -B notes/fold-twelve-appearance-nine-gaps/replay.py

The replay needs a C++20 compiler and the GMP development
libraries. The jobs option changes the number of parallel shape
checks. The replay checks all 23,727,920,916 order-seven tuples,
the 611,586 order-seven survivors, and both residual exclusions.
The field dot products have at most nine residue products and
fit signed 64-bit arithmetic. The derivative matrix arithmetic
checks overflow. The rational row operations use GMP integers
and Python fractions. This is a paper reduction and exact
external arithmetic computation. Twelve appearances with
seven odd gaps remain separate.
