# Exact turn span and the six-edge bound

In the normalized Laurent orbit, let \(s=t+t^{-1}\),
\(p=s-1\), \(Q=1-t\), and \(N(f)=f\bar f\).
At each turn the plane coefficients satisfy
\(N(d)+sN(q)=1\). The span of \(q\ne0\) is the difference
between its largest and smallest Laurent exponents.
Call a turn a reversal if its two stable letters have
opposite signs and a continuation if they have the same sign.
[Actual orbit and signed height](fold-third-pairing-path.md)

## Exact span of a vertex label

In the plane of the two directions next to the middle axis,
use the diagonal generator \(D=\operatorname{diag}(-t,1)\)
and the frame change
\[
 E=\begin{pmatrix}p&s\bar Q\\Q&-p\end{pmatrix}.
\]
The second vertex generator acts by \(ED^{-1}E\), with
\(E^2=I\). The marked axial directions are represented
by \((1,0)^{\mathsf T}\) and \(E(1,0)^{\mathsf T}\).
A turn's coordinate pair is the column of the intervening
vertex operator, measured from the incoming marker with the
outgoing marker as input. Switching to the other marked
frame conjugates by \(E\) and exchanges the generators up to
inversion. [Vertex plane model](fold-one-pivot-pairing.md)

Remove the boundary powers that fix the incoming and outgoing
marked directions. This changes the transverse coordinate
only by a Laurent unit. Indeed the left axial power is diagonal
in the incoming frame, and the right axial power scales the
outgoing marked column by a unit. Write the remaining reduced
vertex label as alternating nonzero powers of the generators,
with exponents \(m_1,\dots,m_k\). For a reversal the reduced
label starts and ends in the complementary generator. A
nonbacktracking reversal has \(k\) odd and at least one.
For a continuation it starts and ends in different generators
when nonempty, so \(k\) is even. After expanding the complementary
generator via \(E\), in both cases the turn column is obtained by
starting at \(E(1,0)^{\mathsf T}\) and applying \(k\) diagonal
powers separated by \(E\), with a final \(E\). A diagonal
power has exponent \(m_i\) or \(-m_i\); use \(\ell_i\)
for the effective exponent in action order.

At \(t=\infty\) every entry of \(E\) has upper degree one
and leading coefficient \(\pm1\). A nonzero diagonal shift
of a column with equal degrees makes those degrees distinct.
Applying \(E\) then takes the higher of the two degrees and
adds one, with coefficient \(\pm1\) if the inputs have that
property. At \(t=0\), measure the second coordinate after
dividing it by \(t\). The same matrix in these coordinates is
\[
 \begin{pmatrix}p&t s\bar Q\\t^{-1}Q&-p\end{pmatrix}.
\]
Every entry has lower degree minus one. It takes unequal
lower degrees to their common minimum minus one.
The initial column has equal degrees at each place with
those conventions. Thus the largest exponent of \(q\)
is \(k+1+\sum \max(\ell_i,0)\), and the smallest is
\(-k+\sum \min(\ell_i,0)\) after undoing the second
coordinate's scaling. This proves
\[
 \operatorname{span}(q)=2k+1+\sum_i |m_i|.
\]
The two extreme coefficients of both coordinates are signed
units. Lean checks the two-ended degree calculation for the
alternating plane product. The reduction of vertex labels
to that product is the paper argument above.
[Checked matrix degree calculation](../Proofs/VertexTurnDegree.lean)

In particular a continuation is minimal of span one or has
span at least seven. Reversal spans four through nine come
from one complementary generator power, and their span is
three plus the magnitude of its exponent. This identifies
each low-span reversal label up to powers of the axial
generator on its two sides.

## Opposite three-edge paths

The first endpoint pairing after two internal turns is
\(-s\bar q_1 q_2\), by multiplication of the two transport
matrices. In a six-cycle join a pair of opposite vertices
along its two three-edge routes. Compute the same pairing
on both routes and take Laurent norms. This gives, with
indices taken modulo six,
\[
 N(q_iq_{i+1})=N(q_{i+3}q_{i+4}).
\]
Lean checks the three-edge entry and the norm identity
for equal endpoint pairings. Changing the frame or the unit
representatives of a line preserves these norms. The equality constrains both the
Laurent spans and the cyclotomic orders on opposite
consecutive pairs.

## Four reversals with single powers

A balanced six-cycle with four reversals has turn types
\(C,R,C,R,R,R\) after a rotation, where \(C\) denotes a
continuation and \(R\) a reversal. Suppose the two
continuations are minimal and every reversal reduces to one
complementary power. This case is excluded for all four
reversal exponents.

At a primitive sixth root \(\zeta\), a continuation has
transverse coordinate of magnitude one and order zero at
\(\phi=t^2-t+1=tp\). For a reversal after removing its
axial phases the transverse coordinate is
\[
 q=pQ((-t^{\pm1})^m-1),\qquad m\ne0.
\]
It has order one at \(\phi\) when \(3\nmid m\) and order two
when \(3\mid m\). Let the reversal orders at positions
\(1,3,4,5\) be \(a,b,c,d\). The opposite-pair equation
requires \(a=b+c=c+d\), whence \(a=2\) and \(b=c=d=1\).

At order one, \(|(q/p)(\zeta)|=\sqrt3\), since
\(-\zeta^{\pm1}\) has order three and \(|Q(\zeta)|=1\).
At order two, differentiating \((-t^{\pm1})^m-1\) and
\(p\) gives \(|(q/p^2)(\zeta)|=|m|/\sqrt3\).
Apply the opposite-pair equation to positions \((0,1)\)
and \((3,4)\), divide by \(N(p^2)\), and evaluate at \(\zeta\).
It requires \(|m|/\sqrt3=3\), which no integer satisfies.

## Total span at least 24

In any four consecutive turns of a six-cycle at least two
are nonminimal. If there are exactly three nonminimal turns,
they must alternate. With two reversals, the reversals are
opposite positions in the balanced sign cycle, so at least
four turns are nonminimal. Two nonminimal continuations and
the two reversals give a total of at least
\(2\cdot7+2\cdot4+2=24\). Six reversals have total at least
24. [Earlier four-turn bound](fold-low-span-cycles.md)

With four reversals, a total below 24 forces both
continuations to be minimal and each reversal to have span
at most nine. All four reversals therefore reduce to a
single complementary power, and the opposite-pair argument
excludes this case. This proves the bound for actual
six-edge cycles and for five-edge paths closed by an
additional orthogonal pair. In that latter case the closing
pair has height difference one by the negative-unit test.

The bound and the opposite-pair application are paper proofs.
Pinned Lean build and kernel replay passed. The degree and norm
statements use only `propext`, `Classical.choice`, and `Quot.sound`.
The replay checks the two-ended span formula on explicit
Laurent products and the finite balanced sign patterns.

```sh
lake build Proofs.VertexTurnDegree
(ulimit -s unlimited && lake env leanchecker Proofs.VertexTurnDegree)
python3 -B notes/fold-cycle-span-twenty-four.py
```
