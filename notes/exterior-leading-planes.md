# Leading planes for negative cores and the exceptional pair

Use the primal coordinates \((x,z/t,(y-z)/t^2)\) in the
[exact region test](exterior-cone-inclusion.md).
Write the three coordinates as \((x,y,z)\) within this note,
and for \(q=0,1\) use the two planes
\[
             P_q=\{(x,y,qy): x,y\in\mathbb Q\}.
\]
The leading coefficient of each factor below takes values in
one of these planes. Its restriction from either incoming plane
is an explicit two-by-two integer matrix. This gives a detection
criterion even for factors that fail the single-region test.

## Leading coefficient of an arbitrary negative core

Let \(V\) be any nonempty product in \(H,J,M\). Its scale \(s\)
counts each \(H,J\) once and each \(M\) twice. In the weighted
exterior coordinates, write its matrix scaled by \(t^s\) as
\[
 S=\begin{pmatrix}p&f\\\mathbf q p&g\end{pmatrix},
 \qquad R=g-\mathbf q f .
\]
The scalar \(p\) is a unit at zero, \(f(0)=0\), and
\(\mathbf q(0)=(q,0)^{\mathsf T}\), where \(q=0\) for a final
\(J\) and \(q=1\) for a final \(M\) or \(H\) in action order.
These properties follow from the constant columns of the
primitive polynomial scalings.
The minimal valuation \(d\) of the four entries of \(R\)
is finite. Write \(R_d=[t^d]R\). The primal minimum of
\(V\) is \(d-2s<0\). Its leading action on the first
two coordinates from either plane is the same matrix
\(\det(V)p(0)R_d\). The outgoing plane is \(P_q\).

Indeed the determinant of the exterior matrix is one, so
\(\det R=t^{3s}/p\). In particular \(2d\le3s\), which gives
the strict minimum inequality. Inverting the triangular
factorization
\[
 S=\begin{pmatrix}1&0\\\mathbf q&I\end{pmatrix}
   \begin{pmatrix}p&f\\0&R\end{pmatrix}
\]
gives
\[
 S^{-1}=
 \begin{pmatrix}
   p^{-1}+p^{-1}f R^{-1}\mathbf q&-p^{-1}f R^{-1}\\
   -R^{-1}\mathbf q&R^{-1}
 \end{pmatrix}.
\]
The adjugate of a two-by-two matrix just exchanges entries
and signs, so \(R^{-1}\) has minimum \(d-3s\) and leading
coefficient \(p(0)\operatorname{adj}(R_d)\).
At that minimum the top row of \(S^{-1}\) is zero.
The leading lower-left column is minus the leading lower-right
matrix times \((q,0)^{\mathsf T}\).
Undo the exterior scaling by multiplying the inverse by \(t^s\).
The signed reversal of its transpose transforms the lower-right
adjugate into \(p(0)R_d\) on the first two primal coordinates.
Its third column is zero and its third row is \(q\) times the
second. The remaining sign is \(\det(V)\), as in the
[primal and exterior pairing](exterior-cone-inclusion.md).
In particular the four leading pivot minors give the two-dimensional
action directly, since they are the entries of \(pR\).

For the balanced cores of the [mixed-run proof](exterior-mixed-square-runs.md),
\(s=2N\) and \(d=3N\). The minimum is \(-N\) and the
action is \(D_0(V)\) up to sign, hence invertible from either
incoming plane. An arbitrary core has rank one or two,
with both possibilities already present among the primitive
operations and the balanced examples.

## The other leading actions

Let \(E=Q M^3 J M J M^2 Q\), the factor with the tied
first-row entries in the
[residue-one calculation](exterior-residue-one.md).
Its minimum is \(-8\) and its leading matrix is
\[
 \begin{pmatrix}6&0&1\\-1&0&0\\0&0&0\end{pmatrix}.
\]
From \(P_q\) it gives \((6x+qy,-x)\) on the first two
coordinates, and its output plane is \(P_0\). The
restriction from \(P_1\) has determinant one. From \(P_0\)
it is the rank-one action \((6,-1)^{\mathsf T}x\).
In particular a balanced core ending in a square or a weight
can feed \(E\) without another positive turn.

The positive operators \(H,Q,K\) have minima \(-1,-2,-1\),
respectively. Their leading matrices act from either plane
as \(u x\), with \(u=(-1,0)^{\mathsf T}\) for \(H,Q\)
and \(u=(1,-1)^{\mathsf T}\) for \(K\).
Their output planes are \(P_0,P_0,P_1\), respectively.

## A cyclic scalar test

Consider a cyclic list of these factors. Mark each negative
core with a singular leading action, each positive operator,
and each \(E\) whose preceding factor in action order has
output plane \(P_0\). These are the rank-one restrictions.
All other restrictions are invertible. At a mark write its
rank-one action as \(u\lambda\), with column \(u\) and
row \(\lambda\).
For the interval between a consecutive pair of marks, let
\(A\) be the product in action order of the invertible
restrictions between them. The scalar for this interval is
\(\lambda' A u\), using the outgoing column of the first
mark and the row of the next.

If there is at most one zero interval scalar, the cyclic
Laurent matrix is nonidentity. With no marks all restrictions
are invertible and their product survives. With marks, rotate
the cyclic list to avoid traversing the zero interval, if
there is one. This is possible by cutting immediately before
the next mark and using the corresponding incoming plane
as a space of test vectors. The first mark sends that plane
to its outgoing line. Each later mark multiplies the
current line by the intervening scalar and resets the line.
All remaining intervening restrictions are invertible. The
product of leading coefficients is therefore nonzero.
Every factor minimum is negative. The full primal product
has a nonzero coefficient at their sum.

For example, a cyclic product of balanced cores and copies of
\(E\) is detected whenever every \(E\) immediately follows
a balanced core with output plane \(P_1\). The balanced
core in \(E M^2\) itself fails the original region test.
The signed turn list of that example has even length and
signed sum divisible by four, so the folding transfer applies.
If some \(E\)'s instead follow output plane \(P_0\), the
same claim holds when all or all but one of the scalar
intervals above survive.

The test also detects every cyclic signed word with exactly one
negative turn and arbitrary positive magnitudes. A negative unit
\(J\) has pair action \((x,y)\mapsto(0,x)\), so only the
interval to the following positive operator can vanish.
The negative square \(M\) is invertible on the pair, and
only the interval containing it can vanish. A longer negative
turn is \(H^aM\) with \(a\ge1\). Its leading pair action is
\((x,y)\mapsto\pm(x+y,0)\), by the first row of \(M\).
Only its incoming interval can vanish. Each positive turn
splits into the positive operators used above. The signed
orientation swap gives the same result for exactly one positive
turn. [Signed turn transfer](exterior-turns.md)

There are exact zero intervals. With
\(B=M^3 J M^{18}J\), the normalized leading action sends
\(e_1\) to \(\pm(1,-6,-6)\).
The first coordinate after \(E\) then vanishes and the
leading \(H\) kills that vector. The product
\((H E B)^2\) has two such zero intervals and its coefficient
at the sum of the factor minima vanishes.
This example identifies where the minimum-coefficient
argument needs higher coefficients.

## Checks

Lean verifies the determinant-one and rank-one composition
identities and the strict minimum inequality. The block
inversion and cyclic criterion are paper arguments. The
Laurent replay checks the balanced and arbitrary core
formulas, the exceptional product with two planes, and the
two-zero example.

~~~sh
python3 -B notes/exterior-leading-planes.py
lake build +Proofs.ExteriorLeadingPlanes
lake env leanchecker Proofs.ExteriorLeadingPlanes
~~~
