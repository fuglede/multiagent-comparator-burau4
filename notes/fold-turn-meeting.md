# Meeting columns and four consecutive cuts

[TurnCriterion](../Proofs/TurnCriterion.lean) proves
`Burau4.TurnCollection.faithful_iff_four`. It adds two kinds of
necessary conditions to the [earlier criterion](fold-turn-recovery.md).
The first compares two scans of a cyclic word. The second keeps
two coefficients of an equation on four consecutive cuts. Both
work with unbounded segment lengths and indices.

The challenge remains open. In particular these results restrict
the ten-turn case without eliminating it. See the
[ten-letter lower bound](fold-turn-intervals.md) for the reduction
from braids to words of turns.

The [reflection count argument](fold-turn-mass.md) uses the same
meeting equation to show that a ten-turn identity would require
at least three nonsingleton segments and fourteen atoms.

## How two scans meet

Write \(S\) for the swap and \(M(p)\) for the product of turns in
a list \(p\). A turn is \(X_w S\), where \(X_w\) acts in the last
two coordinates. Write \(q^*\) for `backwards q`, reversing the
order of turns and reversing the indices within each turn. Then
\(M(q^*)=SM(q)^{-1}S\). Omit one turn \(w\) and split the remaining
word into paths \(p,q\) running in opposite directions from it.
After rotation, the original word is \(p,w,q^*\).

An identity gives
\[
 M(p)X_w=SM(q).
\]
Since \(X_w\) fixes the first basis vector, the first columns agree
after swapping the first two entries. This is `Joint.columns` in
[TurnMeeting](../Proofs/TurnMeeting.lean).

Take \(p=b,c,\ldots\) and \(q=a,d,\ldots\), each with at least two
turns. Suppose the [recovery scans](fold-turn-recovery.md) both
succeed. For the scan on \(p\) denote its degree difference,
leading coefficients and optional determinant by \(r,C,P,F\).
Use primes for \(q\). Applying the column identity to the windows
in `TracksAt` gives
\[
 i_a+L_b-i_c+r=0,\qquad \sigma_b P+C=0.
\]
These are exactly the conditions for the next leading terms to
cancel when the scan on \(p\) advances one turn into \(q\).
If \(F\) is known, the next coefficients give an extra equation
\[
 C'(F-\sigma_b k_bP^2)=CP\,\epsilon',
\]
where \(\epsilon'=P'\) when the second scan is unsynchronized and
\(a\) is a singleton, and zero otherwise. Here \(k_b\) is the
second-to-first coefficient ratio. The same equations hold with
the two sides exchanged. `Joint.matching` proves all four, and
[TurnScan](../Proofs/TurnScan.lean) checks them at every anchor
and split. A stopped scan makes no assertion at that split.

**Overlap.** If the two successful scans share a turn, with at
least two other turns per side, both lost exactly one degree at
that turn. In fact, a successful step through a cancellation
leaves difference \(-1\) and an unknown determinant. Applying
the meeting equations at both ends of the shared turn forces
its two gaps to be one. Adding them bounds the length of the
shared segment by one. It is a singleton with matching indices
on the neighboring ends. Another cancelling step is impossible
with an unknown determinant. Thus successful scans cannot
overlap on two turns. These statements are `Joint.overlap` and
`Joint.no_double` in [TurnOverlap](../Proofs/TurnOverlap.lean).

## Ten turns

Use cyclic subscripts and write \(D_i=j_i-i_{i+2}\) as before.
Inverting the Laurent variable replaces every index \(k\) by
\(1-k\), preserving the order of multiplication and negating
every \(D_i\). See [TurnMirror](../Proofs/TurnMirror.lean).

If \(D_i<0\), the next five comparisons contain two adjacent
nonpositive ones. So do the preceding five. For example, start
with turns \(a,b,c,d,e,f,g,h,i,j\) and \(j_a-i_c<0\). Omit turn
\(i\), and try to overlap the forward scan on \(b,\ldots,h\)
with the reverse scan on \(j,a,b,c\). The reverse scan has just
two sites. One of them has strictly positive reversed index
difference, so they cannot form a `Close` pair. Since both scans
cannot succeed, the forward interval has a `Close` interaction,
which gives the required adjacent pair. Reversing and inverting
gives the other flank. See [TurnFlanks](../Proofs/TurnFlanks.lean).

In the ten-bit mask of \(D_i\le 0\), count a true position as
eligible if the adjacent-pair condition holds on both flanks.
Every strictly negative position is eligible. The
[peak bound](fold-turn-peaks.md) gives at least three starts for
each of the strict and weak negative masks. Hence there are at
least three eligible positions. A kernel-checked lemma on ten
Booleans in [TurnDensity](../Proofs/TurnDensity.lean) gives exactly
three starts and six or seven true bits for the weak mask. Its
false bits are the strictly positive positions. Apply the same
argument after inverting the variable.

Thus **each strict sign occupies three or four positions in exactly
three cyclic runs**, with zeros interrupting a strict run.
`decagon_three` in [TurnThree](../Proofs/TurnThree.lean) proves
both sign bounds. There are two to four zeros in total, at least
two of them singleton ties by the earlier `decagon_ties`.

## The scalar equation

The second method starts afresh from a closed word.
Let \(z_i\) be the last coordinate just to the right of turn \(i\).
For any prescribed cuts \(j,k\) we can choose a nonzero starting
column with \(z_j=z_k=0\). This imposes just two homogeneous row
equations in dimension three. The \(z_i\) cannot all vanish by
the nonzero off-diagonal entries of the planes. The swap makes
the same input \(x_i\) appear in two equations
\[
 z_{i-1}=c_a x_i+e_a z_i,\qquad
 z_{i+2}=c_b x_i+e_b z_{i+1}.
\]
Here \(a\) is segment \(i\), \(b\) is the **reversal** of segment
\(i+2\), and \(c,e\) are the last row of the corresponding plane.
See `Peak.killed_pair` in [TurnPeak](../Proofs/TurnPeak.lean).
Eliminate \(x_i\) and substitute \(t\mapsto -t\), an involution.
[TurnFour](../Proofs/TurnFour.lean) gives
\[
 c_b z_{i-1}+c_a e_b z_{i+1}
   =c_b e_a z_i+c_a z_{i+2}. \tag{1}
\]
This holds simultaneously at all cuts, including across the seam.

Choose **arbitrary** integers \(p_i\). Multiply all \(z_i\) by a
common monomial so that every degree is bounded by \(p_i\) and
some bound is attained. Use \(A_i,B_i\) for the coefficients at
\(p_i,p_i-1\). Write \(C_w=H_w-i_w\). In cyclic order the four
term bounds of (1) are
\[
 R=C_b+p_{i-1},\quad S=C_b+L_a+p_i,\quad
 T=C_a+L_b+p_{i+1},\quad U=C_a+p_{i+2}.
\]
`Four.Compatible` equates both sides at \(\max(R,S,T,U)\) and one
degree below. This is a linear system over the integers. The
unknowns at \(j,k\) are all zero, but at least one \(A_i\) must
be nonzero. `Four.compatible` proves this for every pair of cuts
and every integer offset vector. It makes no assumption that a
single \(A,B\) works for different choices.

## A five-edge equality

[TurnLinks](../Proofs/TurnLinks.lean) extracts local consequences.

* If \(S=T>\max(R,U)\), the two middle terms have equal nonzero
  leading multipliers. Hence \(A_i=A_{i+1}\) (`direct`).
* Say a row is at level \(h\) when \(S=T\), \(R=U=S-h\), and
  both segments have \(\sigma=-1\) and \(k=1\). At level one,
  the second equation gives
  \(A_{i-1}+B_{i+1}=B_i+A_{i+2}\).
* A `bridge` is three successive rows at levels \(1,0,1\).
  The level-one equations at \(i-1\) and \(i+1\) give
  \(A_{i-1}=A_i\) and \(A_{i+1}=A_{i+2}\). The second equation
  at \(i\) reduces to
  \[
  B_{i-1}+B_{i+1}+A_{i+1}=B_i+B_{i+2}+A_i.
  \]
  Substitute the two neighboring second equations. All four
  \(B\)'s cancel, leaving **\(A_{i-2}=A_{i+3}\)** (`across`).
  When rows \(i-2\) and \(i+2\) are also direct, this gives
  \(A_i=A_{i+1}\) even at the four-way tie.

Call an edge linked if the direct rule or the last deduction gives
equality across it. There must be at least three unlinked edges
(`three_breaks`). Otherwise prescribe zeros just after the two
exceptions, using extra cuts if necessary. Propagating equality
then forces every leading coefficient to vanish.

[TurnMaxima](../Proofs/TurnMaxima.lean) also allows arbitrary
integer priorities. Pick a highest-priority cut with nonzero
\(A_i\). Its term in any row cannot have a strictly greater bound
than all others. Even a tied maximum is impossible if all other
maximizers have higher priority, since they then have zero leading
coefficient. Nor can an equality link or a five-edge equality
connect it to a cut of higher priority. `three_candidates` proves
that at least three cuts survive these rules for **every** choice
of offsets and priorities, since any two may be prescribed zeros.

## Small certificates

| Path | Kernel-verified obstruction |
| --- | --- |
| [ridge](../Proofs/TurnScanExample.lean), 24 turns | Omit the first turn and split the tail after 15. Both leading comparisons cancel. The first determinant is zero, the opposite scan is synchronized and the residual equation would give \(1=0\). |
| [terraces](../Proofs/TurnLinkExample.lean), 32 turns | Six four-way ties, all edges linked. Every feasible sign assignment in the earlier peak bound has at least six starts. |
| [uneven](../Proofs/TurnMaxExample.lean), 40 turns | At the displayed offsets there are four unlinked edges. The displayed priorities leave just two candidates. |

All three proofs include reducedness, `admissible` and `threeRuns`.
Separate Lean `#guard` diagnostics check `Windows.allSplits` and
`allCuts` on all three, and both `scans` tests on the last two.
The kernel proofs of nonidentity do not depend on these diagnostics.

## Focused checks

```sh
lake build Proofs.TurnCriterion Proofs.TurnScanExample Proofs.TurnLinkExample Proofs.TurnMaxExample
lake env lean --stdin <<'LEAN'
import Proofs.TurnCriterion
import Proofs.TurnScanExample
import Proofs.TurnLinkExample
import Proofs.TurnMaxExample
open Burau4.TurnCollection
#print axioms Interior.Joint.matching
#print axioms Interior.Joint.overlap
#print axioms Interior.Joint.no_double
#print axioms Interior.decagon_three
#print axioms Interior.ridge_excluded
#print axioms Peak.killed_pair
#print axioms Four.scalar
#print axioms Four.compatible
#print axioms Four.across
#print axioms Four.three_breaks
#print axioms Four.three_candidates
#print axioms Four.terraces_excluded
#print axioms Four.terraces_starts
#print axioms Four.uneven_excluded
#print axioms faithful_iff_four
LEAN
for module in TurnMeeting TurnFour TurnMaxima
do
  lake env leanchecker -v Proofs.$module
done
```

The build and these individual replays passed. The audit listed
only `propext`, `Classical.choice` and `Quot.sound`.
