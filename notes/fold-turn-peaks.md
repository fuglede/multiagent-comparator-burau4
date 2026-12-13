# A maximum principle for normalized Burau turns

[TurnPeak](../Proofs/TurnPeak.lean), [TurnRuns](../Proofs/TurnRuns.lean)
and [TurnOffsets](../Proofs/TurnOffsets.lean) prove the following
necessary condition at every positive length. Use the
[normalized turns](fold-turn-intervals.md) in written product order.
In segment \(k\) let \(i_k,j_k\) be the first and last indices and
let \(H_k,L_k\) be its positive outward degrees. All subscripts are cyclic.

**Three runs.** If the path is reduced and the product is the identity,
write down the signs of
\[
 D_k=j_k-i_{k+2}.
\]
Erase zeros. There must be at least three runs of each sign around the
circle. In fact, for any rational offsets \(p_k\) satisfying
\[
 -H_{k+1}<p_k-p_{k+1}<L_{k+1},
\]
the same assertion holds with \(D_k+p_k-p_{k+1}\) in place of \(D_k\).
One may assign either sign independently at every zero. In Lean, true
means negative and `starts` counts transitions from false to true.
The unweighted test is `TurnCollection.threeRuns`.

## Why dimension three matters

Apply the product to any nonzero Laurent column. Write
\((x_k,y_k,z_k)\) for the column at the cut immediately to the right of
turn \(k\). Because the product closes, applying turn \(k\) takes this
column to the column indexed by \(k-1\), including at the cyclic seam.
By the shape of the turn,
\[
 x_{k-1}=y_k,\qquad z_{k-1}=c_k x_k+e_k z_k .
\]
Here \(\deg c_k=H_k-i_k\) and \(\deg e_k=L_k=H_k-i_k+j_k\).
If all \(z_k\) vanished, the second equation would force all \(x_k\)
to vanish, and hence all \(y_k\) as well.

Let \(m=\max_k(\deg z_k-p_k)\), using \(-\infty\) at zero.
Call a cut full when it attains this maximum. The offset inequality
gives \(\deg z_{k-1}<m+p_k+L_k\). Consequently
\[
 \deg x_k\le m+p_k+j_k,
 \qquad \text{with equality exactly when cut }k\text{ is full}.
\]
Indeed, if either summand of the second equation reaches the common
upper bound, the other must reach it too. This argument allows
arbitrarily deep cancellation. Use the inverse plane at turn \(k+2\)
and \(x_k=y_{k+1}\) to get the second bound
\[
 \deg x_k\le m+p_{k+1}+i_{k+2},
 \qquad \text{with equality exactly when cut }k+1\text{ is full}.
\]

The smaller bound identifies the only cut of this pair that can be
full. At a tie either both are full or neither is. Fix arbitrary integer
priorities on the cuts and select a full cut of highest priority.
`Peak.possible` tests whether a cut can be selected using its two
incident comparisons. The set of possible cuts depends only on the
word, offsets and priorities.

For every nonzero starting column, at least one of these cuts has
nonzero last coordinate. Thus their last-coordinate rows have trivial
joint kernel (`Peak.detects`). Any two rows can simultaneously be
killed by a nonzero column. In the first frame require the last
coordinate to vanish. If the second row in that frame is \((a,b,c)\),
use \((-b,a,0)\) for \(a\ne0\) and \((1,0,0)\) otherwise. Change
back by the inverse first frame. Hence there are at least three
possible cuts (`Peak.three_peaks`).

For any nonconstant sign assignment, take the priority at a cut to be
the distance forward to the next change of sign, positive for true
and negative for false. Priorities strictly decrease along true edges
and increase along false edges. The only possible peaks are the
false-to-true transitions. A constant assignment would allow a
monotone ordering of priorities with only one possible peak at the
wrap. This proves `Peak.three_runs`. Giving all ties the next strict
sign produces the executable test.

## An integer certificate for the shifted test

Fix a proposed sign at each comparison. Intersect
\((-H_{k+1},L_{k+1})\) with \((-\infty,-D_k)\) for true and with
\((-D_k,\infty)\) for false. Denote the resulting endpoints by
\(u_k,v_k\). Then `Peak.feasible` tests
\[
 \forall k,\ u_k<v_k,\qquad \sum u_k<0<\sum v_k.
\]
These conditions are necessary and sufficient for realizing all
the proposed signs strictly (`Peak.feasible_iff`). Necessity follows
by summing the differences. For sufficiency choose
\[
 t=\frac{-\sum u_k}{\sum v_k-\sum u_k},\qquad
 p_k-p_{k+1}=u_k+t(v_k-u_k).
\]
The right sides sum to zero, so negative partial sums give the offsets.
When both signs occur, feasibility is also equivalent to realizability
allowing ties (`Peak.feasible_iff_fits`). Each of the two summed bounds
then has at least one strict inequality.

One certificate of nonidentity is therefore a feasible pattern with at
most two false-to-true transitions. A proposed pattern can be checked
with integer arithmetic in one pass over the profiles. For a fixed
length, only patterns with at most four changes of sign need be
considered to find such a certificate. No enumeration is used in the
proof.

## Examples and scope

[TurnRamp](../Proofs/TurnRamp.lean) gives two checked examples.

* `Ramp.excluded` has 40 turns. The nonconstant indices increase from
  0 through 5 and descend, interleaved with zero indices and with a
  final segment \([0,1]\). Doubling this list gives just two negative
  runs after ties are removed.
* `Ramp.shifted_excluded` has 56 turns. It introduces a change of
  direction near the segment \([2,3,2]\) and passes the unweighted
  test. The sign pattern taking the first 14 comparisons of each
  28-turn half to be true and the rest false is feasible and has
  only two starts.

Lean proves reducedness, the earlier `admissible` test and nonidentity
in each example. Both pass `Windows.allSplits` in the Lean evaluator
(`#guard` diagnostics). The proofs of nonidentity do not depend on
these diagnostics. A separate attempt to kernel-reduce the entire
40-turn all-splits test was stopped at eight seconds.

`Burau4.TurnCollection.faithful_iff_feasible_runs` combines these
constraints with the prior reduction. It remains to rule out exact
matrix identities on the surviving domain or exhibit one. Neither
challenge target has been discharged.

The [adaptive coefficient argument](fold-turn-recovery.md) combines
this maximum principle with a local cancellation constraint. It forces
at least two singleton ties at the ten-turn boundary.

## Focused verification

```sh
lake build Proofs.TurnRamp
lake env lean --stdin <<'LEAN'
import Proofs.TurnRamp
open Burau4.TurnCollection
#print axioms Peak.three_peaks
#print axioms Peak.three_runs
#print axioms Peak.feasible_iff
#print axioms Peak.feasible_iff_fits
#print axioms faithful_iff_feasible_runs
#print axioms Ramp.excluded
#print axioms Ramp.shifted_excluded
LEAN
lake env leanchecker -v Proofs.TurnPeak
lake env leanchecker -v Proofs.TurnRuns
lake env leanchecker -v Proofs.TurnOffsets
```

These focused checks passed. The axiom audit reported only
`propext`, `Classical.choice` and `Quot.sound`.
