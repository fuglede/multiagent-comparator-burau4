# Eight odd gaps with seven single-reflection arcs

Suppose a cyclically reduced odd reflection word has eight odd gaps
around a chosen reflection \(T\), with seven arcs consisting of one
\(T\) each. The remaining arc can have arbitrary length and interior
powers. Such a word has no identity square.

Rotate to put the remaining arc \(K_0\) first. It contains an even
number of \(T\)'s because the word has odd length, eight odd gaps, and
seven other copies of \(T\). The [even line normalization](fold-four-reflection-gaps.md)
sets all first-line characters of a candidate involution to one by
integral boundary changes. With \(z=-t\), write
\(A=\operatorname{diag}(z^{-1},z,1)\) and
\(K_i=A^{a_i}TA^{-a_i}\) for \(1\le i\le7\). The residual boundary
change adds \((-1)^i v\) to the initial phase of every arc. Conjugating
by \(\operatorname{diag}(z^c,z^c,1)\) commutes with the swap \(S\)
and adds \(c\) to every initial phase. Take \(v=(a_1-a_2)/2\) and
\(c=-(a_1+a_2)/2\) in the half-power ring. The resulting phases are
\(a_i-a_1\) at odd indices and \(a_i-a_2\) at even indices. The two
changes preserve the Hermitian form, and the final initial and terminal
phases are integral since all interior powers are integral and each
arc has total signed exponent zero. Use the normalized phases
\(a_1=a_2=0\) with five free integers \(a_3,\ldots,a_7\).

## Reciprocity forces a palindrome

Let \(V=S(K_1S)\cdots(K_7S)\) so the normalized product is \(G=K_0V\).
The first row of \(G\) is the first row of \(V\), since \(K_0\)
acts identically on the first coordinate. An involution preserves the
form and is self-adjoint with respect to it, so \(V_{11}\) is reciprocal.

Use \(s=-z-z^{-1}\), \(p=s-1\), \(q=1+z\), and \(\Delta=1-p^2=s\bar q q\).
Write \(L(i_1,\ldots,i_r)=z^{\sum_j\operatorname{sgn}(i_j)a_{|i_j|}}\).
The expansion of the seven simple turns gives
\[
\begin{aligned}
F={V_{11}-p^4\over p\Delta}={}&-p^2[L(1,-3)+L(3,-5)+L(5,-7)]\\
&-p^3[L(1,-5)+L(3,-7)]-p^4L(1,-7)\\
&+\Delta[L(1,-2,4,-5)+L(1,-2,6,-7)+L(3,-4,6,-7)]\\
&+p\Delta[L(1,-4,6,-7)+L(1,-3,5,-7)+L(1,-2,4,-7)].
\end{aligned}
\]
The simple turn's possible transitions are \(1\to2\) with entry one,
\(2\to1\) with \(p\), \(2\to3\) with \(s\bar q z^{a_i}\),
\(3\to1\) with \(qz^{-a_i}\), and \(3\to3\) with \(-p\).
The initial swap means the path starts in row two. It ends in column
one after seven steps. The sole path staying in the first two coordinates
contributes the reciprocal term \(p^4\). Each excursion into coordinate
three contributes \(\Delta\) and a phase difference. The checker also
multiplies the symbolic row directly and verifies
\(p\Delta(F-\bar F)=V_{11}-\bar V_{11}\) as an identity of affine Laurent
expressions.

Since \(p\Delta\ne0\), reciprocity requires \(F-\bar F=0\). Apply the
[seven-gap affine support procedure](fold-seven-gap-one-arbitrary-arc.md#reciprocity-forces-a-palindrome-or-one-of-eight-tuples)
to this expression, starting with its first logarithmic derivative at
\(z=1\). The shared procedure partitions the five integer phases by
possible equalities between affine exponents with coefficients of
opposite sign. At each step a new equality increases the rank. There
is no bound on the values of the five phases. The exact replay visits
62,470 affine states and finds 212 vanishing leaves. Every leaf forces
\(a_i=a_{8-i}\) for \(1\le i\le3\).

## Exclude the palindrome

Each simple arc is an involution. The equalities make
\(V=P K_4 P^{-1}\) with \(P=S K_1 S K_2 S K_3 S\), so \(V^2=I\).
If \((K_0V)^2=I\), then \(VK_0V=K_0^{-1}\). Since \(K_0e_1=e_1\),
this implies \(K_0Ve_1=Ve_1\).

At \(z=1\), all the simple arcs specialize to \(T\). Put \(B=TS\) at
this value. Direct multiplication gives \((B-I)^3=0\),
\((B-I)_{21}=-3\), and \(((B-I)^2)_{21}=-2\). Consequently
\(V_{11}(1)=(B^7)_{21}=-3\cdot7-2\binom72=-63\).
The plane component of \(Ve_1\) has norm \(1-N(V_{11})\) because
\(V\) preserves the form. Its value at \(z=1\) is \(1-63^2\), so this
vector is nonisotropic over the Laurent fraction field. The plane
isometry \(K_0\) has determinant one and fixes the vector. It preserves
the orthogonal line and acts identically on it by the determinant.
Thus it is identity on the plane and on the first coordinate. This
contradicts the [vertex-group plane stabilizer](fold-three-reflection-gaps.md)
for the reduced arc containing \(T\).

The group and form reductions are paper proofs. The coefficient expansion
and phase classification replay use exact arithmetic outside Lean.
Run the checker from the repository root.

```sh
python3 -B notes/fold-eight-gap-one-arbitrary-arc/check.py
```
