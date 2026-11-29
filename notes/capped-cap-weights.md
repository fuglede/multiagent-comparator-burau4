# Boundary-push matrices for all cap choices

## A weighted frame

Use the original four-marked disk and label its cap zero.
Write \(u_1,\ldots,u_4\) for its standard based meridians
and write \(u_0=(u_1u_2u_3u_4)^{-1}\). Give them monodromies
\(X,\lambda_1,\ldots,\lambda_4\) with
\(X\prod_i\lambda_i=1\). In the five evaluations, the weight
of the chosen cap is \(-4\) and all other weights are one.
By taking the meridian monodromies to be the corresponding
powers of \(t\), these are the five Burau local systems.
[Cap changes and weighted Artin chains](arc-three-caps.md)

Let \(D(v)\) be the twisted chain of a based word, with
\(D(vw)=D(v)+\lambda(v)D(w)\) and \(\partial D(v)=\lambda(v)-1\).
For \(s_i=u_{i+1}\cdots u_4\), set
\[
 v_i = \frac{D(s_i^{-1}u_i s_i)}{\lambda_i-1}
       -\frac{D(u_0)}{X-1}.
\]
The first three \(v_i\) are a basis of twisted homology over
the Laurent field when all individual monodromies differ from
one. In fact the meridian chains of
\(s_i^{-1}u_i s_i\), for \(i=1,2,3,4\), are triangular with
nonzero diagonal. The relation between them and \(D(u_0)\)
has a nonzero coefficient along the fourth chain. This last
coefficient is nonzero because the inverse of
\(u_1u_2u_3u_4\) is the inverse of the product of the conjugate
meridians in reverse order. Comparing that fourth coordinate
in the triangular basis makes the coefficient sum of any
dependence between \(v_1,v_2,v_3\) zero. The remaining three
chain coefficients then vanish.

Let \(D_i\) be the three complementary triple twists from
the free boundary-push reduction. To avoid using \(D\) for a
matrix, write \(T_i=(X\lambda_i)\rho_w(D_i)\) for their normalized
matrices. The subscript \(w\) here refers to the weighted
Fox action in the original disk. In the \(v_i\) basis
\(T_i\) is the identity with row \(i\) replaced by
\[
 (T_i)_{ij} =
 \begin{cases}
 X(\lambda_i-1)&j<i,\\
 X\lambda_i&j=i,\\
 \lambda_i-1&j>i .
 \end{cases}
\]
[The original boundary-push generators](capped-boundary-push.md)

For a direct derivation, use the twist \(D_4=(\sigma_1\sigma_2)^3\).
Its Artin action conjugates the first three meridians by
\(Q=u_1u_2u_3\) and fixes \(u_4\). If \(x\) is a cycle with
fourth coordinate \(x_4\), the twisted chain difference is
\[
 \left((X\lambda_4)\rho_w(D_4)-I\right)x
   =x_4\left[X\lambda_4(\lambda_4-1)D(Q)
                   +(X\lambda_4-1)D(u_4)\right].
\]
The bracket equals \((X-1)(\lambda_4-1)\lambda_4 v_4\),
using \(D(u_0)=-X(D(Q)+\lambda(Q)D(u_4))\).
The bridge \(g_i=\sigma_3\cdots\sigma_i\) moves the \(i\)-th
monodromy to slot four. It sends \(u_i\) to a conjugate of
\(u_4\) by the product of the intervening meridians and ones
to its right. The other meridians contain no \(u_4\) in
their images. Thus its fourth row on the original chains
is \(\lambda(s_i)x_i\). It pulls the fourth spoke back to
\(v_i\). Conjugating the last display by the bridge gives
\(T_i-I=v_i F_i\), where
\[
 F_i(x)=(X-1)(\lambda_i-1)\lambda_i\lambda(s_i)x_i.
\]
The \(i\)-th coordinate of \(D(u_0)\) is
\(-1/(\lambda_i\lambda(s_i))\). For the conjugate meridian
\(s_j^{-1}u_j s_j\) that coordinate is zero for \(i<j\),
\(1/\lambda(s_i)\) for \(i=j\), and
\((\lambda_j-1)/(\lambda_i\lambda(s_i))\) for \(i>j\).
These values give the row formula by evaluating \(F_i(v_j)\).

## The joint algebraic question

A nontrivial integral kernel supplies a nontrivial common
kernel element in the free group of pushes of the original
cap. Write it as a word in the three twists. Its normalized
matrix in each of the five local systems is projectively
trivial. In the original cap frame the derivative at one
of the normalized \(i\)-th generator has ones at both
off-diagonal positions in row \(i\) and zeros in the other
rows. A scalar matrix has zero off-diagonal entries.
Consequently the three signed exponent totals of the word
are all zero.

In every cap frame the determinant of \(T_i\) is \(X\lambda_i\).
The signed totals therefore make each complete normalized word
determinant one. A scalar rational Laurent matrix with
determinant one in dimension three is the identity. Thus a
hypothetical integral kernel gives a nontrivial word with
identity products in all five frames. Conversely a nontrivial
balanced word with these identities yields a witness in the
original frame. The normal reduction also lets the word be
taken trivial under all four peripheral deletions.
[Normal intersection](arc-three-caps.md)
[Free push certificate and deletions](capped-boundary-deletions.md)

## Leading Lie coefficients

For weights \(w_0,\ldots,w_4\) in one of the five choices
above, set \(t=1+h\). The linear part \(L_i\) of \(T_i\) has
row \(i\) given by \(w_i+w_0\mathbf 1_{j=i}\).
Let \(F_d\) be the degree \(d\) term of the formal exponential
product of a free word. The first three deletions kill each
coefficient whose monomial omits one of the three letters.
In the first degree with a nonzero \(F_d\), it is a homogeneous
free Lie element. The fourth deletion sends the third
generator in this term to \(-a-b\). Its coefficient maps
and the five evaluations at \(L_1,L_2,L_3\) must all vanish
on that leading term. The lower terms vanish before applying
the substitutions, so the leading term needs only their
linear parts.

| Degree | Basis using all three letters | Fourth-deletion rank | Rank with original cap | Rank with all caps |
| --- | ---: | ---: | ---: | ---: |
| 3 | 2 | 2 | 2 | 2 |
| 4 | 9 | 3 | 6 | 9 |
| 5 | 30 | 6 | 11 | 26 |
| 6 | 89 | 9 | 12 | 24 |
| 7 | 258 | 18 | 23 | 43 |

At degree four one minor uses the fourth-deletion
coefficients of \(aaab,aabb,abbb\) and six matrix entries.
The entries are \((1,1),(1,2),(2,1)\) for cap zero,
\((1,1),(1,2)\) for cap one, and \((1,1)\) for cap two.
In the ordered Lyndon basis
\(aabc,aacb,abac,abbc,abcb,abcc,acbb,acbc,accb\)
its determinant is \(-32000\). The certificate checks
the entries from their bracket definitions and a scaled
left inverse in Lean.
[Degree-four certificate](../Proofs/CapWeightQuartic.lean)
The independent kernel checker passes. The injectivity
theorem uses only the permitted axioms.

Thus a common kernel word selected by the deletions has
\(F_1=F_2=F_3=F_4=0\). Its degree-five coefficient,
if nonzero, lies in a four-dimensional subspace. These
constraints apply to unrestricted signed syllable powers.
The weighted frame argument and the passage from free
words to Lie coefficients are paper arguments. The rank
calculation and the weighted Artin frame comparisons use
exact arithmetic.

~~~sh
python3 -B notes/capped-cap-weights.py
lake build +Proofs.CapWeightQuartic
ulimit -s unlimited
lake env leanchecker Proofs.CapWeightQuartic
~~~

## Exact replay at twenty-three syllables

The circulation enumerator gives 5,027 lattices from 30,724
canonical twenty-three-syllable color templates. Apply the full
cubic and quartic conditions above and restrict to the locus
where all syllable exponents are nonzero. There the first signed
exponent can be used as a projective scale for the homogeneous
constraints. With the lower coefficients zero, the fifth matrix
and deletion coefficients only use the linear substitution maps.
Thus their exact constraints come from the fifth term of the
noncommutative exponential product.

The replay multiplies the truncated series over the rational
polynomial ring, verifies the coefficients against direct symbolic
expansion, and saturates by the product of the normalized exponents.
For the sixth-order tests it restores the actual signed first
exponent using a reciprocal variable. The degree-six fourth-deletion
Magnus series and the original-cap Laurent series provide the
final exclusions.

| Test that excluded the lattice | Lattices |
| --- | ---: |
| Cubic | 2,970 |
| Quartic substitution | 1,824 |
| Quartic saturation | 202 |
| Fifth order with all caps | 27 |
| Sixth order of the fourth deletion | 2 |
| Sixth order of the original Laurent matrices | 2 |

The two final patterns are `01010101020201010101202` for the
deletion and `01010102020201010120202` for the Laurent test.
Each has two nine-dimensional lattices, with the same spans in
the independent deletion solver. All four exclusions also follow
from that solver followed by its original-cap sixth-order tests.
There is no surviving lattice at this syllable count.
[Circulation input format](capped-boundary-deletions.md#circulation-bases-for-the-first-three-deletions)

~~~sh
c++ -O3 -std=c++17 notes/capped-boundary-colors.cpp -o /tmp/capped-boundary-colors
c++ -O3 -std=c++20 notes/capped-boundary-circulations.cpp -o /tmp/capped-boundary-circulations
/tmp/capped-boundary-colors 23 | /tmp/capped-boundary-circulations > /tmp/capped-boundary-lattices-23.txt
python3 -B notes/capped-cap-weight-jets.py
python3 -B notes/capped-cap-weight-jets.py /tmp/capped-boundary-lattices-23.txt
~~~

The final command can also run in disjoint shards by passing
`--shard INDEX COUNT`, with indices beginning at zero.

## Short checks on retained exponent equations

One can impose the quartic and fifth-order equations together
before adjoining the inverse of the exponent product. Reducing
that product modulo the unlocalized ideal first gives the same
open locus. Affine exponent forms differing only by a nonzero
constant factor require one inverse factor. The optional
`--singular` mode implements these changes over the rationals.
The calibration checks its basis against SymPy on small exact
examples, including an example that reduces the product before
adjoining its inverse.

After sixth order, a univariate equation with no rational root
excludes a normalized integral exponent tuple. A semidefinite
quadratic also gives linear equations. Write it as
\((x,1)^{\mathsf T}D(x,1)\) with a symmetric rational matrix
\(D\). If \(D\) or \(-D\) is positive semidefinite, a real
zero satisfies \(D(x,1)^{\mathsf T}=0\). The replay adds the
nonzero rows of this equation and checks the strengthened
rational ideal. The argument applies to real zeros, so it
also applies to the rational projective exponent coordinates.

At twenty-four syllables, the stopped computation excluded
14,133 of the 14,424 circulation lattices. For the lattice
indexed 116 of the zero-based circulation output, the exact
sixth-order basis includes \(e_3^2-e_3/3+2/3\), of discriminant
\(-23/9\). Both rational basis engines reproduced the exclusion.
The computation leaves 291 lattices unclassified.

At twenty-five syllables, the recorded sixth-order basis for
lattice 267 contains
\[
 e_3^2-e_3e_6/3+2e_3+2e_6^2/3-e_6/3+1
    =(e_3+1-e_6/6)^2+23e_6^2/36 .
\]
Its vanishing forces \(e_6=0\) and \(e_3=-1\). Another
recorded basis equation is \(9/4\) plus a polynomial
divisible by \(e_6^2\). Hence these equations also exclude
the lattice. This short exclusion uses the recorded basis
and makes no claim about the other twenty-five-syllable cases.

~~~sh
python3 -B notes/capped-cap-weight-jets.py --singular
~~~
