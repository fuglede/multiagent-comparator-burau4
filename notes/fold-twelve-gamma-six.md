# Twelve syllables in the sixth lower central subgroup

Let \(F\) be the free folding group on \(a=\sigma_3\sigma_1^{-1}\)
and \(b=\sigma_2a\sigma_2^{-1}\). The convention for brackets is
\([g,h]=ghg^{-1}h^{-1}\). The degree-five class of a word in
\(\gamma_5(F)\) is its image in \(\gamma_5(F)/\gamma_6(F)\).
This is the quotient used by the Lean cubic task. In Lean's indexing
these are `Burau4.FirstJet.layer 4` and `Burau4.FirstJet.layer 5`,
respectively, and the class is read by `Burau4.CubicJet.degreeFiveProjection`.
Equivalently it is the homogeneous weight-five term of the
Magnus expansion. Sending the generators to exponentials
instead of one plus a variable preserves this leading term
for words in \(\gamma_5(F)\).

**Claim.** A nonidentity cyclically reduced folding word with
twelve syllables in \(\gamma_6(F)\) has nonidentity integral Laurent
matrix. In particular any integral folding kernel word with
twelve syllables must have nonzero degree-five class.

Use the step convention
\[
w=a^{x_0}b^{y_0}\cdots a^{x_5}b^{y_5},\qquad
p_i=\sum_{j\le i}x_j,\quad q_i=\sum_{j<i}y_j.
\]
The [repeated-height proof](fold-twelve-gamma-six/twelve-syllables.md) uses only
\(\gamma_5\) and two homogeneous degree-five relations and
therefore applies to every word in \(\gamma_6\). All six horizontal
heights and all six vertical heights are distinct.

## Constant weights and rank constraints

In \(\gamma_6\), the two pure moment identities extend through
degree four. Vandermonde and Lagrange interpolation show
that on each axis the weighted steps use a constant rather
than affine numerator. Thus
\[
y_i=\frac{\lambda}{\prod_{j\ne i}(p_i-p_j)},\qquad
x_i=\frac{\mu}{\prod_{j\ne i}(q_i-q_j)}
\]
for nonzero real constants \(\lambda,\mu\). Also
\(W_{01},W_{02},W_{03},W_{12}\) all vanish on each axis. For the
last two equations, the two weight-five terms with two
vertical letters lie on independent free Lie brackets.
Writing \(U_j=(\operatorname{ad}X)^jY\), they are
\(W_{03}[U_0,U_3]/12\) and \(W_{12}[U_1,U_2]/4\).

Use rank zero for the smallest height of each axis. On the
horizontal axis, cyclic rotation, reflection and chronological
reversal reduce to 38 rank orders, as described in the
[six-distinct note](fold-twelve-gamma-six/six-distinct-heights.md). These symmetries
are realized on words by conjugacy, inversion of the first
generator, and word inversion followed by inversion of the
second generator, respectively. The Lean theorem
`Burau4.Nielsen.reword_ker` gives the generator inversions.

The exact replay excludes 14 ranks using the three generic
binary quadratics. For the constant numerator, the four
necessary polynomials are the constant-column coefficients
of \(W_{01},W_{02},2W_{03},W_{12}\) after clearing a common
positive Vandermonde factor. The replay divides each
polynomial by positive height differences. A polynomial
with coefficients strictly of one sign cannot vanish.
In three cases where this test leaves mixed signs, a
pseudo-remainder has strict coefficient sign. The input
polynomials both vanish at a putative solution, so the
pseudo-remainder must also vanish. The three pairs are

| Rank order | Dividend | Divisor | Variable permutation |
| --- | --- | --- | --- |
| \(014532\) | \(W_{02}\) | \(W_{12}\) | \((0,1,4,2,3)\) |
| \(015243\) | \(W_{01}\) | \(W_{12}\) | identity |
| \(032415\) | \(2W_{03}\) | \(W_{12}\) | identity |

The polynomial names denote the inputs after clearing
denominators and stripping positive factors. In each
pseudo-division step, multiply the dividend by a nonzero
positive integer and subtract a monomial multiple of the
divisor to cancel its highest divisible term.

Normalize the sign of the vertical scale so \(y_i\) is
positive at horizontal rank zero. The sign of \(y_i\) is
then \((-1)^{\operatorname{rank}(p_i)}\). Likewise the sign
of \(x_i\) is \(\pm(-1)^{\operatorname{rank}(q_i)}\) with one
choice of sign for the entire axis. On the other hand
\[
\operatorname{sgn}x_i=\operatorname{sgn}(p_i-p_{i-1}),\qquad
\operatorname{sgn}y_i=\operatorname{sgn}(q_{i+1}-q_i).
\]
The replay tests all 720 vertical rank permutations for
each remaining horizontal rank. It applies the same
polynomial exclusions to the vertical rank after
canonicalization and checks both alternating signs.
The only ordered pair is
\[
\operatorname{rank}(p)=(0,1,3,5,4,2),\qquad
\operatorname{rank}(q)=(4,5,3,1,0,2).
\]
The second list also has canonical rank order \(013542\).

## The last pair forces symmetry

Use \((a,b,c,d,e)\) for the positive gaps in the sorted
horizontal list in this section only. For rank \(013542\),
the constant-numerator \(W_{12}\) condition reduces,
after removing positive factors, to
\[
F(a,b,c,d,e)=b(c-2e)(b+c)+e(d-b)(d-b+e)=0.
\]
The replay verifies this polynomial identity. Reflecting
the horizontal axis and rotating by three retains the
same rank order, giving
\(F(e,d,c,b,a)=0\) as well. Reflection preserves the
necessary vanishing because \(W_{12}\) changes by lower
\(W_{01},W_{02}\) terms under translation and a sign under
negation.

The two equations imply \(\operatorname{sgn}(a-e)=
\operatorname{sgn}(b-d)\). For \(d>b\), set \(u=d-b>0\).
The reflected equation says
\[
G(a)=d(c-2a)(d+c)+a u(u-a)=0.
\]
The derivative is negative on \(a>0\), since
\(u^2<d^2<2d(d+c)\). Substitution from the first equation gives
\[
G(e)=-eu\left(\frac{d(d+c)}{b(b+c)}(e+u)+e-u\right)<0,
\]
because \(d(d+c)/(b(b+c))>1\). Hence \(a<e\).
Reflection covers \(d<b\), and \(d=b\) gives \(c=2a=2e\)
directly. The same sign comparison applies when the
gaps are read in reverse, and therefore also applies
to the vertical list in descending order.

For any ascending six-height list with successive positive
gaps \(a,b,c,d,e\), the ratio of the absolute endpoint
barycentric weights, first divided by last, is
\[
R(a,b,c,d,e)=
\frac{(b+c+d+e)(c+d+e)(d+e)e}
     {a(a+b)(a+b+c)(a+b+c+d)}.
\]
Pair the factors in reverse order across numerator
and denominator. If \(a>e\) and \(b>d\), then each of
the first three paired ratios is strictly less than one,
so \(R<e/a\). For \(a<e\) and \(b<d\), one has \(R>e/a\).

Call the gaps in the descending vertical list
\((\tilde a,\tilde b,\tilde c,\tilde d,\tilde e)\), interpreted
as positive successive differences. In the surviving
two rank orders, the highest vertical height is \(q_1\),
the lowest is \(q_4\), and the neighboring extremes are
\(q_0,q_3\). Hence
\[
\tilde a/\tilde e=|y_0|/|y_3|=R(a,b,c,d,e).
\]
The exponents at the same two vertical endpoints have
magnitudes \(|x_1|=a\), \(|x_4|=e\), so
\[
a/e=R(\tilde a,\tilde b,\tilde c,\tilde d,\tilde e).
\]
If \(a>e,b>d\), the first relation yields
\(\tilde a/\tilde e<e/a\) and \(\tilde a<\tilde e\).
The vertical sign comparison gives \(\tilde b<\tilde d\).
The second relation now yields
\(a/e>\tilde e/\tilde a>a/e\), impossible. Reflection
handles \(a<e,b<d\). Thus \(a=e,b=d,c=2a\).

The surviving Laurent candidates have the centrally
symmetric height shape ruled out by the
[grouped trace proof](fold-twelve-gamma-six/six-distinct-heights.md).
In fact the moment argument classifies the free words
in \(\gamma_6\) with twelve cyclic syllables up to the
stated symmetries. They have that half-turn form, with
vertical ratio \(v/s=(3A+B)/B\). The same note proves
the converse and verifies an explicit free word in this
class. Therefore the length assertion for \(\gamma_6\)
uses the Laurent representation in the final step.

## Evidence

The kernel containment in \(\gamma_5\), its degree-five
projection, and Nielsen invariance are existing Lean
results. The twelve-syllable deductions above are paper
arguments with finite exact arithmetic certificates. No
Lean formalization is included. The full twelve-syllable
question reduces to words with six distinct noncentrally
symmetric heights on both axes and a nonzero degree-five
class satisfying the landed cubic congruences.

## Replay

From the repository root run

```sh
cd notes/fold-twelve-gamma-six
python3 check-five-height-identities.py
g++ -O2 -std=c++20 six-rank-certificates.cpp -o /tmp/burau-six-ranks
/tmp/burau-six-ranks
python3 test-six-ranks.py
python3 half-turn-collapsed.py
```
