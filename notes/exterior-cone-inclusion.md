# Detection by proper inclusion of the normalized region

Use the weighted exterior coordinates \((X,Y,W=tZ)\) of the
[mixed-run proof](exterior-mixed-square-runs.md). Write
\[
 \mathcal C=\{(X,Y,W)\ne0:\min(\nu(X),\nu(Y))\le\nu(W)\}.
\]
Its complement in the nonzero vectors is \(\mathcal D\).
All matrices act invertibly and membership is unchanged by
scalar multiplication. We may use the Laurent field or the
nonzero integral Laurent triples.

If a factor \(L V U\) sends \(\mathcal C\) into \(\mathcal C\),
it sends it into a proper subset whenever the following conditions
hold. The core \(V\) is any nonempty word in \(H,J,M\), and
\(L,U\) are words in the positive operators \(H,Q,K\), including
the empty word. In particular every product of such factors is
detected by the region criterion once each preserves \(\mathcal C\).
The conditions on the initial and final residual pair still apply.
The numerical padding budget and the strict drop from the seed
can be dropped.

## The missed point

On the exterior square, the polynomial scalings of \(H,J,M\)
have respective first columns at \(t=0\)
\[
   (-1,-1,0)^{\mathsf T},\quad
   (-1,0,0)^{\mathsf T},\quad
   (1,1,0)^{\mathsf T}.
\]
The other columns have zero constant, and the third column
is divisible by \(t^2\). These properties survive under products
of the scaled matrices. In particular the first entry at zero
in the first column of the scaled core is a unit, and its third
entry is zero there. Therefore \(V\) sends the outside vector
\(x=(t,0,1)^{\mathsf T}\) into \(\mathcal C\). After the polynomial
scaling its first entry has valuation one and its third has
valuation at least two.

Each positive operator preserves \(\mathcal C\) by the
[positive unit and padding calculations](exterior-unit-padding.md).
Thus \(L V x\in\mathcal C\). Its unique preimage under \(L V U\)
is \(U^{-1}x\), which belongs to \(\mathcal D\) since \(U\)
preserves \(\mathcal C\). The point is missed in the image of
the region. Injectivity and region preservation propagate a
missed point through each further factor. The same vector \(x\)
also verifies that each of \(H,Q,K\) maps a point from outside
into \(\mathcal C\), so positive factors can be used on their own.

The cyclic conclusion follows by rotating to any suitable
factorization. The argument uses the region preservation proved
by the [mixed block](exterior-mixed-square-runs.md),
[positive unit](exterior-unit-padding.md), and
[rank-one](exterior-rank-one-gaps.md) criteria. For example
\(J^{2r}M^{3m}K\) has the regular outgoing direction for every
\(r,m\ge1\) by the paired unit and square formulas. Its previous
valuation lower bound was \(1-r-3m<0\). The strict inclusion
proves detection for all products of these factors.

## A left positive unit can recover the pair

Suppose a core has nonnegative residual area and finishes with
vertical residual at common order \(R\). If the first pair is
already at order at most \(R\), it lies in \(\mathcal C\).
Otherwise divide by \(t^R\) in all three coordinates, so the
constants are \((0,0,w)\) with \(w\ne0\).
Write \(x_1=[t]X\) and \(y_1=[t]Y\) at this scale. The scaled
matrix of \(K\) has first row
\(t^2(1-t)(X-Y)+t^3W\), second row
\(-t(1-t)X-t^2Y\), and third row \(tX\).
If \(x_1\ne0\), the second and third rows start in degree two
and have coefficients \(-x_1,x_1\). If \(x_1=0\), the first
row at degree three is \(w-y_1\), and the third row has order
at least three. Here \(y_1\) equals the first linear residual
coefficient. Nonnegative area implies \(w-y_1\ne0\).
Hence \(K\) can replace the recovering \(Q\). More generally
either recovery works whenever this nonzero difference is proved
directly. In particular \(K M^{3m+1}J^{2r} K\) is a proper
region inclusion with no positive square.

## An exact matrix test for region preservation

For an invertible exterior matrix \(S\), let \(A=S^{-1}\).
Preservation of \(\mathcal C\) by \(S\) is equivalent to
preservation of \(\mathcal D\) by \(A\). The latter holds
exactly when, for \(d=\nu(A_{33})\),
\[
 \nu(A_{ij})\ge d\quad\text{for all }i,j,
 \qquad \nu(A_{13}),\nu(A_{23})>d .
\]
Indeed \(A e_3\in\mathcal D\) forces \(A_{33}\ne0\)
and the two strict inequalities. If \(\nu(A_{3j})<d\) for
\(j=1\) or \(2\), the vector \(e_3-(A_{33}/A_{3j})e_j\)
is outside and its image has third entry zero. After clearing
denominators this gives the same contradiction over integral
Laurent polynomials. With \(\nu(A_{3j})\ge d\), testing
\(e_3+t e_j\) then forces \(\nu(A_{ij})\ge d\) for \(i=1,2\).
Conversely, divide by \(t^d\). The resulting matrix is integral
at zero and its third column has nonzero leading third entry
with the other two constants zero. This sends every outside
vector into the outside region.

For a primal folding matrix, use the adjusted coordinates
\((x,z/t,(y-z)/t^2)\) and write its matrix as \(G\).
The inverse weighted exterior matrix is the transpose of
\(G\) with the order reversed and signs on the middle row
and column, up to the unit determinant of a turn.
This follows from the pairing
\((12,13,23)\longleftrightarrow(e_3^*,-e_2^*,e_1^*)\)
and the weight \(W=tZ\). Consequently the test amounts to
\(G_{11}\) attaining the matrix minimum valuation, with
\(G_{12},G_{13}\) strictly higher. This also detects exact
failures of region preservation without searching over vectors.

The [residue-one calculation](exterior-residue-one.md) extends
the preservation theorem to actual inputs where two successive
unit residual steps lose extra degrees.

## Checks

Lean verifies proper inclusion for padded permutations and
nonidentity of their products. The Laurent conversion and
the exact matrix test are paper proofs. The replay checks the
primitive witness, examples below the former budget, and the
left unit recovery.

~~~sh
python3 -B notes/exterior-cone-inclusion.py
lake build +Proofs.ExteriorConeInclusion +Proofs.ExteriorResidueOne
lake env leanchecker Proofs.ExteriorConeInclusion
lake env leanchecker Proofs.ExteriorResidueOne
~~~
