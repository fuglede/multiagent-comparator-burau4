# Two-level bands, signed cubes and vertex intersections

**Lean-verified partial results.** Import `Proofs.CompassBandTests`
and open `Burau4.Compass.Signal.Band`. The main reduction is
[`faithful_iff_tests`](../Proofs/CompassBandTests.lean).
It covers all four-strand kernel braids over the integral Laurent ring.
The remaining identity problem is unbounded and has not been settled.

The [vertex intersection theorem](fold-compass-vertex.md) continues
the double-coset analysis when the signed quadratic test vanishes.
It also gives a family of nested commutators whose entire list of
generator choices can be recovered from the Burau matrix.

## What any kernel word must do

Use the [signed walk encoding](fold-compass-signal.md). For each
step of label \(i_j\in\mathbb Z\) and direction \(\epsilon_j=\pm1\),
let \(h_j\) be the lower of its two endpoint heights, starting at
height zero. Define
\[
 s_j=\epsilon_j i_j+2\sum_{k>j}\epsilon_k i_k .
\]
These are `label` in the new modules. The affine band test takes
**any** integers \(m,r\), and uses residuals
\(x_j=s_j-r-mh_j\). Write \(d(x)=\max(-x,0,x-1)\) for the distance
to \(\{0,1\}\).

[`wide`](../Proofs/CompassBandCriterion.lean) proves that in a
nonempty freely reduced walk with identity matrix, **each**
direction of travel satisfies both inequalities
\[
 \#\{j:\epsilon_j=\epsilon,\ x_j\notin\{0,1\}\}\ \ge 2,\qquad
 \sum_{j:\epsilon_j=\epsilon} d(x_j)\ \ge 3 .
\]
Thus one exception of *any magnitude*, or two exceptions each
one unit outside, exclude a kernel word. There is no upper bound
on the number of steps on the band, the number of direction changes,
or the labels on the opposite steps.

For a positive two-letter product on \(b,a^{-1}\), form the list
of the counts of \(a^{-1}\) strictly to the right of each \(b\),
in reading order. If a distinct positive word has the same matrix,
this list, indexed from zero, must depart from **each** pair of
lines \(r+mj,r+mj+1\) at least twice with total distance at least
three. See [`positive_spread` and `positive_rigid`](../Proofs/CompassBandPositive.lean).
For example choose a nonincreasing list of nonnegative counts
\(3(n-1-j)+e_j\) for \(0\le j<n\) with arbitrary \(e_j\in\{0,1\}\)
except at one index. Any positive word with that list is the only
positive word with its matrix.

Two other results apply at arbitrary length.

* [`survives`](../Proofs/CompassBandTracking.lean) extends the previous
  one-direction rounding theorem. The denominator can now vary
  affinely with height, provided it stays positive at all traversed
  edges.
* [`double_unique`](../Proofs/CompassBandDouble.lean) recovers two
  vertex factors flanking a fixed word from the matrix of the
  product, under a single signed quadratic condition on that word.

## The additional moment readings

Write \(W\) for the matrix `Signal.run`, \(n=\sum\epsilon_j\),
\(a,b\) for the first two counters of `Signal.count`, and
\(E=\sum\epsilon_j s_j^2\). Here \(a,b\) are integers. Let \(R=(2,2,-1)^t\)
and use the Laurent coefficient moments \(\mu_j\) of the previous
calculation, so \(\mu_j W\) is the derivative of order \(j\) at zero
after \(z=\exp(t)\).
Write \((U,V,Z)^t=(\mu_2 W)R,\ B=U+2Z\) and
\(C=(1,1,4)(\mu_3 W)R\). The new formulas are
\[
\begin{aligned}
 Z&=6E+12E_1-4(a+2b)^2-2n^2,
   &E_1&=\sum_j\epsilon_j h_j s_j^2,\\
 C+12aB+192a^2b&=48K-12(a+2b),
   &K&=\sum_j\epsilon_j s_j^3 .
\end{aligned}
\]
[`correct_run`](../Proofs/CompassBandWeight.lean) and
[`formula_run`](../Proofs/CompassBandThird.lean) prove these
identities by the product rule and reversible updates. Prepending
an up step increases \(E_1\) by the old \(E\). Prepending a down
step decreases it by the new \(E\). For \(K\), add the signed cube
of the newly prepended stair label. Both integers vanish on the kernel.

For the rounding test, the previous curve is
\[
 g(h)=u+vh+w\binom h2+\alpha(-1)^h+e_{h\bmod3},
 \qquad(e_0,e_1,e_2)=(p,q,-p-q).
\]
Choose integral parameters and put \(D(h)=D_0+D_1 h\).
The recovered quadratic form \(D_0 E+D_1 E_1\) allows the cost
\(3(4D(h)s^2-2(4g(h)+1)s)\) on each edge. When \(D(h)>0\) the
unique minimizing integer is the nearest integer to \(g(h)/D(h)\)
with ties rounded upward. On a closed walk the signed sum of the
edge minima is zero. The signed sum of the actual costs vanishes for
an identity. If every up step is minimizing then so is every down
step, and conversely. Any reversal would then cancel freely.
The [potential calculation](../Proofs/CompassBandFraction.lean)
works also for negative heights. `Band.pathM_rigid` gives the
positive version of this test.

## Why the affine line is arbitrary

Now let \(a,b\) denote the two folding generators. In the abstract
free group, a signed walk is a product of powers of \(a^i b^{-1}a^i\).
In [`plain_eq`](../Proofs/CompassBandShear.lean) it becomes
\[
 a^{2\sum\epsilon_j i_j}\prod_j a^{-s_j}b^{-\epsilon_j}a^{s_j}.
\]
The initial power vanishes on the kernel. Change \(b\) to \(a^{-m}b\)
and conjugate by \(a^r\). Pushing the powers of \(a\) to the right
replaces \(s_j\) by \(x_j=s_j-r-mh_j\). The terminal exponent from
the shear vanishes since the walk is closed.
[`slide_eq`](../Proofs/CompassBandSlide.lean) handles the two
directions separately, using the lower endpoint in both cases.
These Nielsen operations and exchanging \(a,b\) preserve the kernel
and nontriviality. We arrive at
\[
 Y(v)=\prod_j b^{-x_j}a^{-\epsilon_j}b^{x_j}.
\]
Here \(v\) is the list of residuals and directions. The labels 0
and 1 give precisely the [vertex generators](fold-hnn-orbit.md).

The new list can be lifted back to signed walk coordinates.
[`label_onto` and `plain_kernel`](../Proofs/CompassBandLift.lean)
use the inverse triangular change of variables and the earlier
drift lemma to prove this without an extra axis factor. Hence
the signed sums of the first three powers of the residuals vanish.

## Distance and the case of one exception

A letter \(b^{-x}a^{\pm1}b^x\) uses at most \(2d(x)\) stable
letters outside the vertex group. Conjugate the nearer vertex
generator by the remaining power of \(b\).
[`radius_bound`](../Proofs/CompassBandDistance.lean) applies the
[ten-turn lower bound](../Proofs/TurnBound.lean) to show that
the total distance over both directions is at least five.

Let \(P(x)=x(x-1)=d(x)(d(x)+1)\) and \(Q(x)=(2x-1)P(x)\).
The two directions have equal sums of \(P\) and equal sums of \(Q\).
If one direction has total distance at most two, its sum of \(P\)
is at most six. The opposite side must have distance at least three,
hence both sums of \(P\) must be six. The only possible distance
patterns are one two against three ones. But the absolute sum of
\(Q\) on the first side is 30 and on the second side at most 18.
This proves the distance bound in [`three`](../Proofs/CompassBandBound.lean).

If one side has only one outlier \(j\), every opposite outlier \(i\)
satisfies \(P(i)\le P(j)\). Use
\[
 (2j-1)\big((2j-1)P(i)-Q(i)\big)
 =2\big((j-i)^2+P(j)-P(i)\big)P(i).
\]
The right side is nonnegative, and the sum of the left sides is zero.
Thus every opposite outlier equals \(j\), and there is exactly one.
See [`single`](../Proofs/CompassBandSingle.lean). It remains to rule
out the resulting matrix identity with two inverse excursions.

## A matrix intersection calculation

Work in the normalized reflection frame after \(t=-z\), before
the extra diagonal scaling used for `Signal.run`. Write \(A,B\)
for the images of \(a,b\). Then
\[
 A=\operatorname{diag}(z^{-1},z,1),\qquad
 B(1)=L=\begin{pmatrix}0&-3&-4\\1&0&0\\0&2&3\end{pmatrix}.
\]
Vertex matrices preserve the first coordinate and the complementary
plane as subspaces. They have value \(I\) at \(z=1\).
[`Vertex`](../Proofs/CompassBandVertex.lean) records that for
some integers \(m,n\) the first coordinate multiplier is \(z^{-m+n}\)
and the derivative on the plane is
\[
 \begin{pmatrix}m-9n&-12n\\6n&8n\end{pmatrix}.
\]

Suppose \(F,G\) are vertex matrices and \(F X=X G\), with \(X(1)=I\).
Let \(y,z'\) be the lower two entries of the derivative of the first
column of \(X\). If \(y+z'\ne0\), then **\(F=G=I\)**.
Indeed \(X_{00}\ne0\), so the vertex multipliers coincide. The
lower part of the first column of \(X\) is a plane eigenvector of
\(F\) with that multiplier. Differentiating twice gives
\[
 (2m-10n)y-12nz'=0,\qquad 6ny+(m+7n)z'=0.
\]
The determinant in \(m,n\) is \(12(y+z')^2\), so in particular
\(m=n\) and the multiplier is one. The plane has determinant one
and a nonzero fixed vector, so its trace is two.
[`trivial`](../Proofs/CompassBandTrivial.lean) concludes by the
[trace-three theorem](../Proofs/CompassPivotThree.lean) for
determinant-one isometries. These arguments use scalar identities
over the Laurent domain.

For \(X=B^{-j}A^k B^j\), the derivative is
\(L^{-j}\operatorname{diag}(-k,k,0)L^j\). Use
\[
 L^j e_0=(1-j^2,j(2-j),j(j-1))^t,\qquad
 (0,1,1)L^{-j}=(-j,1-j,1-2j).
\]
Thus [`gen_projection`](../Proofs/CompassBandOutlier.lean) gives
\(y+z'=3kj(1-j)\). This is nonzero for every exceptional label
and \(k=\pm1\). In the case of two opposite excursions the word
has form \(U X V X^{-1} W\) with vertex factors \(U,V,W\).
The intersection result forces the matrix of \(V\) to be one.
The vertex group is faithful by the zero-stable-letter case,
so \(V=1\) already in the group. The remaining product \(UW\)
is again in the vertex group. This proves
[`two_free`](../Proofs/CompassBandInside.lean), excluding a
nonidentity kernel braid in the one-outlier case.

The same derivative adds across products of the conjugates, all
of which have value \(I\). For any fixed signed middle list \(v\),
the transverse sum for \(X=Y(v)\) is
\(3\sum_j\epsilon_j P(x_j)\). If this is nonzero then equality
of the matrices of \(U X V\) and \(U' X V'\) implies \(U=U'\) and
\(V=V'\) as reduced lists on the two vertex labels. This is
[`double_unique`](../Proofs/CompassBandDouble.lean).

## Verification

The 25 new `CompassBand…` modules passed individual Lean checks
and individual `leanchecker` replays. The axiom audits for the
moment readings, transverse intersection, double-coset uniqueness,
band bounds, positive and signed rigidity and the final reduction
reported only `propext`, `Classical.choice` and `Quot.sound`.
These proofs use no enumeration of candidate words.
`kernel_test` maps every nonidentity kernel braid to an admissible
walk. For a surviving identity walk, `Signal.candidate_braid`
constructs the witness from its underlying `Signal.Candidate`.
Neither challenge target is discharged here.
