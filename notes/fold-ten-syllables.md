# The quadratic filter excludes ten cyclic syllables

Every nonidentity word in \(\gamma_5\) of the rank-two free group has
at least twelve cyclic syllables. This strengthens the consequence
of the [quadratic Burau filter](fold-second-jet.md) to all folding words of at most ten
cyclic syllables, with unrestricted integer exponents. The proof
uses signed moments and an exact finite calculation of polynomial
coefficients.

## Necessary moment identities

Conjugation preserves the fifth lower central subgroup, so work with a
cyclically reduced representative. Abelianization excludes a nontrivial
pure power. For a word using both generators, choose a cyclic presentation
\[
 w=a^{x_0}b^{y_0}\cdots a^{x_{r-1}}b^{y_{r-1}}
\]
with all exponents nonzero. Denote the horizontal positions after the
horizontal steps by \(p_i\), and the vertical positions before the
vertical steps by \(q_i\). Indices are cyclic, with
\(x_i=p_i-p_{i-1}\) and \(y_i=q_{i+1}-q_i\).
Both exponent sums are zero for a word in \(\gamma_5\).

The affine-action argument in the quadratic-filter notes gives
\[
 \sum_i y_i p_i^j=0,\qquad
 \sum_i x_i q_i^j=0\qquad(0\le j\le 3).
\]
Map one generator to dilation by \(X\) and the other to translation
by 1 over \(\mathbb Q[X,X^{-1}]\). The linear part of every commutator
is one. At \(X=1\) the affine image is abelian,
so the commutator subgroup maps to translations divisible by \(X-1\).
Conjugation by an affine map with linear part \(X^n\) scales a
translation by \(X^n\). Thus each successive lower-central bracket
adds a factor of \(X-1\). The two choices of dilating generator give
\(\sum_i y_i X^{p_i}\) and \(\sum_i x_i X^{q_i}\), after choosing the
origin at the word's starting point. Their derivatives through degree
three vanish at \(X=1\). Falling factorials span the polynomials of
degree at most three, yielding the stated moments. Translating either
axis preserves their vanishing.

There is also the mixed identity
\[
 M=\sum_i p_i^2(q_{i+1}^2-q_i^2)=0.
\]
To see this, send \(a,b\) to \(\exp(X),\exp(Y)\) in the group of
units of the rational noncommutative power series truncated above
degree four. A commutator of elements starting at degrees \(i,j\)
starts at degree \(i+j\), so a word in \(\gamma_5\) maps to one.
For the directed horizontal and vertical path, the coefficient of
a monomial is its corresponding ordered iterated integral.
Expanding the product of the step exponentials proves this by
sorting integration times by step. The product \(x(t)^2y(t)\)
for path coordinates measured from the start is twice the sum of
the ordered integrals \(XXY,XYX,YXX\) up to time \(t\), by sorting
three integration times. Integrating against \(dy\) shows that
\(\oint x^2y\,dy\) is a linear combination of degree-four
coefficients, all zero. Translating the coordinate origin adds
only lower-degree ordered integrals, which also vanish.
Vertical steps contribute \(p_i^2(q_{i+1}^2-q_i^2)/2\) to this
integral, proving the mixed identity.

## Distinct positions

If a list has at most four distinct positions, Vandermonde
interpolation through degree three forces the signed steps at each
position to sum to zero. Every such position occurs at least twice
because all individual steps are nonzero.

With at most four pairs the argument applies to both lists. Each
then has at most two positions. Adjacent positions differ in each
cyclic list, so both lists must alternate between two values. Each
parity of the indices then has a fixed horizontal position and
a fixed nonzero signed vertical step, contradicting zero total
vertical step at that position.

At five pairs, any list with at most four distinct values would
likewise have at most two. An odd cyclic list with different
adjacent positions cannot alternate between two values. Thus each
list has five distinct positions.

## Five pairs

Rotate the pairs so that \(p_0\) is minimal, then translate that
horizontal position to zero. Write \(P_0<P_1<\cdots<P_4\) for
the sorted horizontal positions and \(a,b,c,d>0\) for the four gaps
in this order. In the rest of the proof these letters denote gaps.
Let \(p=(p_0^*,\ldots,p_4^*)\) be the sequence of their ranks. For
\(Q=\prod_{i<j}(P_j-P_i)\), the vertical step at horizontal rank \(k\)
is proportional to
\[
 \frac{Q}{\prod_{j\ne k}(P_k-P_j)}
  =(-1)^k\!\prod_{\substack{i<j\\ i,j\ne k}}(P_j-P_i).
\]
Taking the coefficient of degree four in the Lagrange interpolation
formula for a polynomial of degree at most three verifies that this
vector is in the nullspace. The four Vandermonde rows are independent,
so the nullspace has dimension one. Its global scale may be taken
positive by reversing all vertical signs. Rescaling the vertical
steps and positions multiplies both tested degree-two-in-vertical
moments by the same nonzero square and preserves their zeros. The horizontal
increments also have alternating signs in the rank order of
the vertical positions, up to their own global sign.

There are only 24 possible orders \(p\) with first rank zero.
Eight admit no vertical rank order satisfying the two alternating
sign conditions. In eight more, either
\(H=\sum_i x_iq_i^2\) or \(M\) is a nonzero coefficient polynomial
with all coefficients of the same sign in the four positive gaps,
after stripping positive factors. Thus its value cannot be zero.
The exact coefficient replay checks both assertions.

For the remaining eight orders, the replay divides each moment
polynomial by factors of the form \(P_j-P_i>0\). Then the mixed
equation has the form \(B a=A\) in the table. Substituting
\(a=A/B\) into the horizontal moment and clearing its denominator
gives the displayed necessary polynomial, up to a nonzero rational
factor and factors \(P_j-P_i>0\).

| Horizontal orders | \(A\) | \(B\) | Necessary polynomial |
| --- | --- | --- | --- |
| 01243, 03421 | \(d^2+cd+bd-b^2\) | \(b-d\) | \((b-d)[c^2+(3d-b)c-(b^2-bd-d^2)]\) |
| 01342, 02431 | \(-d^2-2cd-bd+bc+b^2\) | \(d-b\) | \((b-d)(b^2-bd-d^2)\) |
| 03124, 04213 | \(b(c+d)\) | \(b-d\) | \((b-d)(b^2+bd-d^2)\) |
| 03214, 04123 | \(bc\) | \(b+d\) | \((b+d)(b^2-bd-d^2)\) |

The case \(B=0\) is impossible. The last row has \(B>0\). In the
other rows equality \(b=d\) gives \(A\ne0\). The
last three rows then force a rational root of
\(r^2\pm r-1\), where \(r=b/d\). The rational-root theorem reduces both
possibilities to \(r=\pm1\), neither of which is a root.

For the first row put \(r=b/d\), \(s=c/d\),
\(L=r^2-r-1\). The mixed equation and \(a>0\) give \(r>1\)
and \(s>L\). Indeed the numerator is positive when \(r\le 1\),
which cannot give a positive gap through the denominator
\(r-1\). The horizontal equation gives
\(L=s(s+3-r)\). Subtracting \(s\) yields
\(L-s=s(s+2-r)<0\), so \(s<r-2\) and \(r>2\).
But \(L-(r-2)=(r-1)^2>0\), contradicting \(s>L\).
This exhausts the orders of the five pairs.

Run `python3 notes/fold-ten-syllables.py` from the repository root.
The finite calculation checks exact integer coefficients and the
rank-order table. The deduction from the free group, positivity,
and the last elimination cases are paper proofs.
