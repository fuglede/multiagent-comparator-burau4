# Leading Laurent coefficients of odd reflection words

An integral kernel square of an odd cyclically reduced reflection
word requires trace one. The three reflection matrices here are
the color matrices of the exact necklace sweep.
[Reflection reduction and trace screen](fold-odd-reflection-sweep.md)

## Balanced root coordinates

Make the injective substitution \(t=-y^3\). In the normalized
Laurent lattice, use the root columns of
\[
 K=\begin{pmatrix}
 1&y^{-2}&0\\
 -1&-y&-(y^2+y^{-1})\\
 0&0&y^2
 \end{pmatrix}.
\]
Its determinant is \(1-y^3\), so it gives a change of basis
over the Laurent field. Write \(a=y+y^{-2}\) and
\(b=y^2+y^{-1}\). In this basis reflection \(i\) is
\(I-e_i f_i\), with
\[
 f_i(e_i)=2,\qquad f_i(e_{i+1})=a,\qquad f_i(e_{i-1})=b
\]
using indices modulo three. The replay checks all three
intertwining identities by Laurent matrix multiplication.

For a cyclically reduced word, let \(d_j\in\{1,2\}\) be the
difference between color \(j+1\) and color \(j\) modulo
three, including the closing turn. Set \(W=\sum_j d_j\).
The trace has no exponent above \(W\) in \(y\). Expand
the product into subsets of the rank-one factors. The trace
of the selected factors is a product of the scalar pairings
between consecutive selected vertices around the cycle.
The upper degree of each such factor is the direct directed
color distance, namely the sum of the intervening turns
reduced to \(0,1,2\) modulo three.

Thus a subset contributes to degree \(W\) precisely when
all its intervening turn sums are at most two. Equivalently,
the deleted vertices each have two turns of size one and
no two deletions are neighbors. All retained factors have
leading coefficient one. An original odd word with \(k\)
deleted vertices therefore contributes sign \(-(-1)^k\).

If the turn sizes are mixed, a run of \(r\) turns of size
one gives \(r-1\) eligible vertices in a path. The signed
independent-set sum for a path of length \(j\), measured
in vertices, satisfies \(P_0=1\), \(P_1=0\), and
\(P_j=P_{j-1}-P_{j-2}\). Hence
\[
 [y^W]\operatorname{tr}(G)
 =-\prod_{r\text{ a run of size-one turns}} P_{r-1}.
\]
In particular this coefficient vanishes precisely when
some run length is two modulo three. For a cycle consisting
only of size-one turns, the eligible graph is a cycle and
the signed sum is \(P_{n-1}-P_{n-3}\). An odd closing
length has \(n\equiv3\pmod6\), giving leading
coefficient two after the product sign. All size-two
turns give leading coefficient minus one.

Inverting \(y\) exchanges the roles of the two directed turn
sizes. Thus a trace-one candidate of either orientation must
have a run of each of the two sizes whose length is two
modulo three. This proves nonvanishing for the complementary
family at arbitrary length.

## Partial conjugation and an exact obstruction

The free product automorphism that sends color one to the
conjugate by color zero and fixes the other colors preserves
the trace test. In the original normalized frame write
\(S=R_0\), \(A=R_1R_0\), and \(B=R_0R_2\).
Conjugating the Laurent-conjugated matrices by
\(\operatorname{diag}(1,1,-t)\) fixes \(S\), sends
\(\bar A\) to \(A^{-1}\), and sends \(\bar B\) to \(B\).
Hence the partial conjugation replaces the trace by its
Laurent conjugate. Color permutations give the other choices
of fixed and moved color. A kernel candidate remains subject
to the leading-coefficient condition after any such
partial conjugation and cyclic reduction.

The cyclic word `01202010121` has vanishing upper-bound
coefficients at both Laurent ends. None of the six individual
partial conjugations shortens its cyclic word. Its exact
Laurent trace nevertheless differs from one. Thus the two
extreme coefficients and one-step length reduction leave a
nontrivial case for the full trace criterion.

The length-21 word `010101201210210102102` passes both
leading-coefficient screens and the two centered height
moment screens in every color relabeling. This remains true
for all cyclically reduced results of one or two partial
conjugations. The exact trace has both a \(t^9\) term and a
\(-t^{-9}\) term. The replay exhausts these partial
conjugations and verifies the extreme terms in both matrix
frames. This gives an exact obstruction to combining the
first leading coefficient with the two moments at that
depth.

## Polynomial transfer for the remaining trace

Let \(P e_j=e_{j+1}\) and put \(r=y^{-3}\). After a
diagonal change of basis, the normalized turn matrices
\(y^{-1}R_0P\) and \(y^{-2}R_0P^2\) become
\[
 X=\begin{pmatrix}
 -(1+r)&-(1+r)&-r\\1&0&0\\0&1&0
 \end{pmatrix},\qquad
 Y=\begin{pmatrix}
 -(1+r)&-r&-r(1+r)\\0&0&r\\1&0&0
 \end{pmatrix}.
\]
The trace of the original product is \(r^{-W/3}\) times the
trace of the corresponding word in \(X,Y\). This follows by
writing \(R_i=P^iR_0P^{-i}\) and collecting powers of \(P\)
between factors. The two characteristic polynomials are
\[
 (z+r)(z^2+z+1),\qquad (z+1)(z^2+rz+r^2).
\]
Thus all runs can also be evaluated as polynomial transfer
blocks. A proof is still needed to rule out equality of the
transfer trace to \(r^{W/3}\) on the remaining words.

The arguments above are paper deductions. The Python replay
checks the basis and leading-coefficient formula on 1,038
binary necklaces through length 15, the partial conjugation
through length 11, and the exact length-11 obstruction.

```sh
python3 -B notes/fold-reflection-leading-terms.py
```
