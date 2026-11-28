# A primitive-span bound for twelve syllables

Let \(w=a^{x_0}b^{y_0}\cdots a^{x_5}b^{y_5}\) be a nonidentity
cyclically reduced folding word in the integral Burau kernel.
Set \(p_i=\sum_{j\le i}x_j\) and \(q_i=\sum_{j<i}y_j\).
The **primitive span** of a height list is the distance between its
largest and smallest entries divided by the greatest common divisor
of its successive sorted gaps.

**Claim.** If \(w\) has twelve cyclic syllables, each axis has
primitive span at least \(201\) and at least one primitive sorted gap
of size at least \(41\). Consequently
\(\sum_i |x_i|\ge 402\), \(\sum_i |y_i|\ge 402\), and \(w\) has at least
\(804\) letters in the free generators \(a,b\).

## Reduction to the finite scan

The quadratic jet puts \(w\) in \(\gamma_5\) and restricts its
degree-five class. The [twelve-syllable analysis](fold-twelve-gamma-six.md)
derives distinctness of both height lists and excludes the zero
degree-five class. Use the coordinates and mixed equations from its
[repeated-height proof](fold-twelve-gamma-six/twelve-syllables.md)
and [binary-quadratic reduction](fold-twelve-gamma-six/six-distinct-heights.md).
For the horizontal axis the necessary relations are
\[
 y_i=\frac{\alpha+\beta p_i}{\prod_{j\ne i}(p_i-p_j)},\qquad
 W_{01}=W_{02}=2W_{03}-9W_{12}=0,\qquad
 W_{rs}=\sum_{i<j} y_i y_j(p_i^r p_j^s-p_i^s p_j^r).
\]

Translate the least horizontal height to zero and divide all its
gaps by their common divisor. Every original \(x_i\) is then the
computed horizontal step multiplied by the same positive integer.
Translation preserves the three wedge conditions, using the
lower-order equations, and scaling preserves each zero by
homogeneity. The scaled heights are rational and the original
\(y_i\) are integral, so the equation for the affine numerator
determines \((\alpha,\beta)\) over the rationals. The scan allows
every rational projective numerator, accommodating any common
nonzero scale of the vertical steps. Thus the opposite pure
moment \(\sum_i x_i q_i^3\) is an exact test on the normalized
reconstruction. Multiplying the horizontal steps by \(d\ne 0\)
and vertical steps by \(c\ne 0\) multiplies this moment by \(dc^3\).
Changing the origin for \(q\) preserves its vanishing once the lower
pure moments vanish.

The rank order is cyclically rotated to start at the least height.
The 38 canonical rank orders additionally use reversal of the
chronology and reflection of the horizontal values. These operations
preserve kernel membership. In the conjugate-generator expansion
\[
 w=\prod_i (a^{p_i}ba^{-p_i})^{y_i}
\]
they come from word conjugacy, inversion followed by the substitution
\(b\mapsto b^{-1}\), and \(a\mapsto a^{-1}\), respectively.
They preserve the primitive span. Basis swap preserves kernel
membership as well, so the same proof bounds the vertical axis.
These Nielsen invariances are already verified in Lean.

## Exact arithmetic

The three wedge equations are homogeneous binary quadratics with
coefficient columns ordered as \(\alpha^2,\alpha\beta,\beta^2\).
Clearing their common Vandermonde denominator gives the integer
matrix in the six-distinct note. Its determinant must vanish. The
symbolic predecessor computes each determinant as an integer
polynomial and divides only by positive height differences. The
scan uses the residual cubic and checks its degree before evaluating.
The divided factors are nonzero throughout the positive gap domain.

For each rank the loops visit all \(\binom{200}{5}=2{,}535{,}650{,}040\)
positive ordered gap tuples with sum at most 200. The exact cubic
test and the gcd condition together retain 3,161,538 profiles
across the 38 ranks. The scan bounds the absolute sum of all
intermediate terms by the sum of absolute coefficients times
\(200^3\), and verifies that this fits in signed 64-bit arithmetic.

A pair of coefficient rows has cross product \((A,B,C)\).
When the cross product is nonzero, a common root requires it to be
proportional to \((\alpha^2,\alpha\beta,\beta^2)\). In particular
\(B^2-AC=0\) for each pair, including when the cross product
is zero. The scan computes these integer identities modulo
\(1{,}000{,}000{,}007\) as necessary conditions. The modular products
fit in signed 64-bit arithmetic since residues are below the
modulus, the largest height is at most 200, and products of any
two residues are below \(2^{63}\).

The rational replay recomputes the unreduced coefficient rows and
returns every common rational projective root. Two independent rows
determine the projective null line, including \(\alpha=0\).
When the row rank is one, the replay takes the rational roots of
its single quadratic, with the root at infinity if present.
If all rows vanish, the replay fails. It verifies that the 1,524
modular survivors have exactly 1,524 rational projective roots.
Three normalized profiles have nonzero opposite cubic moment.

| Horizontal rank | Primitive gaps | \(\beta/\alpha\) | Opposite cubic moment for \(\alpha=1\) |
| --- | --- | ---: | ---: |
| \(012453\) | \((11,3,11,9,12)\) | \(-11/170\) | \(1/3195279629498880000\) |
| \(012453\) | \((17,3,34,10,30)\) | \(-1/24\) | \(7/64669545045548649676800\) |
| \(014352\) | \((6,10,7,4,7)\) | \(-11/276\) | \(-5/6723169072666066944\) |

The remaining 1,521 profiles all have \(x_{i+3}=-x_i\) and
\(y_{i+3}=-y_i\). These identities survive independent rescaling
of the two axes. The original integral words therefore have the
form \(h\iota(h)\), where \(\iota\) inverts both generators.
On \(\gamma_5/\gamma_6\) the automorphism acts by negation,
and \(\iota(h\iota(h))=h^{-1}(h\iota(h))h\). As this quotient is
torsion-free, a half-turn word in \(\gamma_5\) is in \(\gamma_6\)
and is excluded by the preceding twelve-syllable theorem.

This excludes the domain of the scan. Five positive primitive gaps
summing to at least 201 include a gap of size at least 41.
A closed sequence visiting both extreme heights has total variation
at least twice its span. The original height span is at least its
primitive span, giving the two variation bounds in the claim.

## Replay and scope

Run `bash notes/fold-twelve-primitive-gaps/replay.sh` from the repository root. The statement combines
Lean-checked prerequisites, paper deductions, and exact finite
computations. The new finite computation is outside Lean.
Twelve-syllable words with primitive span bigger than 200 on both
axes remain outside this exclusion.
