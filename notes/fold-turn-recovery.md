# Tracking Laurent coefficients through cancellations

Use the [normalized turns](fold-turn-intervals.md) and the
[cyclic maximum principle](fold-turn-peaks.md). The new Lean results
are in the namespace `Burau4.TurnCollection.Interior`.

The [next step](fold-turn-meeting.md) compares recovery scans from
opposite sides of one turn and derives a simultaneous system of
equations on four consecutive cuts.

## What an identity would require

For three consecutive segments \(a,b,c\), compare the last index of
\(a\) to the first of \(c\). Write \(D=j_a-i_c\). A *singleton tie*
means \(D=0\) and \(b\) has length one.

**At ten turns there must be at least two distinct singleton ties.**
This is `decagon_ties` in [TurnDecagon](../Proofs/TurnDecagon.lean).
The ten-turn boundary is the first length left open by the
[stable-letter bound](../Proofs/StableTen.lean). Neither the index
magnitudes nor the lengths of the segments are bounded.

Two results at arbitrary length \(n\ge4\) are in
[TurnSteps](../Proofs/TurnSteps.lean).

* In every interval of \(n-4\) consecutive comparisons there must be
  a \(D\le -2\), a \(D=0\), or a \(D=-1\) whose middle segment is
  strictly decreasing of length two or three. This is
  `index_witness` after rotating the word. Reading backwards and
  reversing the indices within every segment gives the same rule
  with the signs flipped and increasing segments.
* If every \(D\) is \(1\) or \(-1\), there must be at least two
  strictly decreasing and two strictly increasing segments of
  length two or three. In `short_segments` the counts are of
  positions, so a repeated segment can contribute more than once.
  To force a second occurrence, rotate a first one out of the
  interval.

`Burau4.TurnCollection.faithful_iff_decagon_ties` incorporates the
ten-turn result and the executable test below into the faithfulness
criterion. The remaining task is to exclude all surviving matrix
identities or produce one. The ten-turn case remains open.

## A signed scalar recurrence

Write \(H,L,i,j\) for the segment profile, with \(H-i+j=L\). After
substitution \(t=-z\), the nonzero plane entries of a turn start as
follows. The entries in each table are in the order \(d,b,c,e\) of
the plane rows, as in the [degree tables](fold-turn-intervals.md).

\[
 \begin{pmatrix} H&H+j\\H-i&L\end{pmatrix},\qquad
 \begin{pmatrix}\sigma&\sigma\\-\sigma&-\sigma\end{pmatrix},
 \qquad
 \sigma=(-1)^{1+\#\text{ascents}}.
\]

The first table gives the degrees and the second gives the leading
coefficients. The ratio of the next coefficient to the first is
the same in all four entries,
\[
 k=\text{length}-\#\{\text{adjacent differences of absolute value one}\}
 \ \ge 1.
\]
[TurnLeading](../Proofs/TurnLeading.lean) and
[TurnRecurrence](../Proofs/TurnRecurrence.lean) prove these formulas
by multiplying in one conjugated reflection at a time.

Remove the first and last turns from an identity. The remaining
matrix \(U\) satisfies \(U_{1,0}=0\) in zero-based indexing. Indeed,
the first row of the first turn and the second column of the last
turn pick out exactly this entry in the full product's \((0,1)\)
position. Each triple \(a,b,c\) in this interior supplies a site
with
\[
 g=D+L_b,\quad \sigma=\sigma_b,\quad k=k_b
\]
and a flag recording whether \(b\) is a singleton. This leaves
\(n-4\) sites. Cyclic cuts omit every possible string of four.
For the reversed path the corresponding gap is \(H_b-D\), since
reversing a segment interchanges its outward degrees.

A window \((m,A,B)\) bounds a Laurent polynomial above by degree
\(m\) and gives the coefficients at \(m,m-1\). Define
\[
 S_{h,w,K}(m,A,B)=(h+m,wA,w(B+KA)).
\]
Add windows by retaining the top two positions relative to the
larger bound. Starting with \(u=v=(0,1,0)\), process sites from
right to left by
\[
 (u,v)\longmapsto (u+S_{-g,\sigma,-k}v,\;u).
\]
This is `count`. Its first window must end with both coefficients
zero.

To see why this scalar computation works, track the first column
of the product beginning with turns \(b,c\). For some \(h,w,K\)
with \(w^2=1\), the windows on the three coordinates in row order
are
\[
 S_{h+i_c-L_b,w\sigma_b,K-k_b}v,\qquad
 S_{h+i_b,-w,K}t,\qquad S_{h,w,K}u .
\]
Initially \(t=u\). Prepending \(a\) computes the same new window
for the middle and last coordinates after normalization, while
the old \(t\) replaces \(v\). This is the invariant
`TracksAt` and the lemma `advance_at`. The extra window \(t\)
will matter when lowering a bound.

There is also a sign restriction on the first cancellation.
[TurnResonance](../Proofs/TurnResonance.lean) defines
\(G([])=0\), \(G(s::l)=-g_s-G(l)\). Each interior must contain
a consecutive nonempty block of sign product \(-1\) with \(G=0\)
and \(G>0\) on every proper nonempty suffix. A singleton block
has zero gap. All gaps in a longer block are strictly negative.
Indeed, until such a block occurs, the difference between the two
window bounds equals the gain of a prefix of the processed suffix.
Multiplying its sign product by the two leading coefficients gives
a positive number. A strict comparison restarts or extends this
prefix. A tie can cancel only with negative sign product.

## Lowering the degree after cancellation

A fixed pair of coefficients eventually loses information.
[TurnRecovery](../Proofs/TurnRecovery.lean) instead keeps the
difference \(r=u.m-v.m\), the two nonzero leading coefficients
\(C=u.A\), \(P=v.A\), and, when known, the integer
\[
 F=u.B\,P-C\,v.B.
\]
It also records whether \(t=u\) is guaranteed. Even when this flag
is false, their bounds and first coefficients agree. For
\(q=g+r\), the candidate next coefficient is
\[
 C'=\begin{cases}
 \sigma P & q<0,\\
 C+\sigma P & q=0,\\
 C & q>0 .
 \end{cases}
\]
If it survives, \(r'=\max(-q,0)\), \(P'=C\), and the flag becomes
true. When the incoming flag is true, the new determinant is
\[
 F'=\begin{cases}
 0 & q>1,\\
 \sigma PC & q=1,\\
 \sigma(-F-kPC)+[q=-1]C^2 & q\le0 .
 \end{cases}
\]
In particular a strict comparison can recover a lost determinant.

If \(C'=0\), then \(q=0\). The coefficient one degree lower is
\[
 Y=(F-\sigma kP^2)/P.
\]
The proof of the division uses the tie equation \(C=-\sigma P\).
When \(F\) is known and \(Y\ne0\), lower the bound by one and
continue with \((r',C',P')=(-1,Y,C)\), unknown determinant and
false flag. In all other cancellation cases the computation stops
with an inconclusive result. Thus a successful scan certifies
nonidentity. `recovery_obstruction` proves that every interior
of an identity must stop.

**The correction after a drop.** The new second coefficients
of \(u,t\) need not be known individually. Their difference is
exactly \(P\) when the newly applied plane is a singleton, and
zero otherwise, where \(P\) now denotes the stored previous lead.
[TurnSkew](../Proofs/TurnSkew.lean) proves this by taking the
determinant identity
\[
 e\,y'-b\,z'=(de-bc)x
\]
for the plane acting on \(x,z\). The determinant is a sign.
Comparing the second coefficients after lowering samples the
right side at \(H+L-2\) above the leading degree of \(x\).
Only a singleton can contribute there, and its determinant is
\(-1\). Consequently with false incoming flag and \(q>0\), the
first two cases of the update for \(F'\) gain an extra \(CP\) on
a singleton. For \(q\le0\) the determinant remains unknown.

## From the recurrence to a local restriction

Call a zero gap with negative sign a *drop site*. Whether it
actually cancels depends on its suffix. [TurnSpacing](../Proofs/TurnSpacing.lean)
proves that every interior must contain at least one of the following.

1. Two adjacent nonpositive gaps, at least one of which is not a drop site.
2. A drop site next to a gap of one, in either order.
3. Two drop sites with one site between them, where that middle site
   has gap two, negative sign and a segment of length at least two.

The key is that arbitrarily long runs of drop sites are harmless
on their own. Starting from \(r=0,C=P\) and a known \(F\ge0\),
one drop gives \(r=-1, CP>0\) because \(k>0\). A second gives
\(r=1, CP<0\). A third gives \(r=0,C=P\) and a known positive
determinant. The cycle can repeat. A separating gap of at least
two restores a nonnegative determinant except possibly in case 3.
For the borderline singleton gap of two the correction above
cancels the negative term. The remaining comparisons are strict or
reinforce the leading coefficient. In the absence of all three
patterns the scan therefore succeeds.

[TurnInterior](../Proofs/TurnInterior.lean) applies these statements
to every cut and to its reverse. The reverse matrix is the inverse
conjugated by the swap. `allCuts` checks the two fixed coefficients
and the adaptive scan in both directions. Each individual scan
takes one pass over its sites.

## Why two singleton ties are necessary at ten turns

In each spacing pattern there are adjacent sites satisfying
\(g\le1\) or \(g=2\) with nonsingleton segment. In either case
\(D\le0\). If \(D=0\), the segment is a singleton or a strictly
decreasing pair, since \(L\) is at least the length and a
two-index ascent has \(L\ge3\). In the reverse direction the
analogous pair is strictly increasing.

Keep every nonzero \(D\) and every singleton tie. At other ties
write \(-1\) for a middle segment whose last index is smaller than
its first and \(+1\) otherwise. Call the resulting numbers \(d_i\).
Every six consecutive positions of a ten-turn identity must now
contain adjacent \(d_i\le0\) and also adjacent \(d_i\ge0\).
The [three-run theorem](fold-turn-peaks.md) applies to both the
weak and strict negative signs of \(d_i\), since every tie of the
original comparison can be assigned either way.

[TurnMasks](../Proofs/TurnMasks.lean) proves a finite lemma on just
ten Boolean signs. If the weak negative mask has at least three
starts and has a neighboring true pair in every six positions,
clearing at most one bit either leaves fewer than three starts or
leaves some six positions without a neighboring false pair. Lean
checks this by kernel reduction on ten Booleans and the possible
single deletion, with a value for no deletion. Passing from weak
to strict negatives must therefore clear at least two bits.
Exactly the singleton ties are cleared.

## Examples and checks

[TurnRecoveryExample](../Proofs/TurnRecoveryExample.lean) proves
nonidentity for two reduced examples.

* The 18-turn example recovers from five cancellations in one
  interior. Every feasible choice of offsets in the earlier
  maximum principle has at least six starts.
* The 28-turn example alternates drop sites with singleton gaps
  of two over long stretches. It uses the determinant correction.

For each example the kernel proves reducedness, the earlier
`admissible` and `threeRuns` conditions, vanishing of the fixed
coefficient pair at the displayed cut, and a successful recovery.
Lean evaluator diagnostics also check the older all-splits test
and vanishing of the fixed pair at every cut in both directions.
No proof depends on these diagnostics.

The following focused checks passed. The axiom audit reported
only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build Proofs.TurnDecagon Proofs.TurnRecoveryExample
lake env lean --stdin <<'LEAN'
import Proofs.TurnDecagon
import Proofs.TurnRecoveryExample
open Burau4.TurnCollection Interior
#print axioms Interior.closure
#print axioms Interior.resonance
#print axioms drop_tracks
#print axioms recovery_obstruction
#print axioms spacing
#print axioms both
#print axioms index_witness
#print axioms short_segments
#print axioms two_zeros
#print axioms decagon_ties
#print axioms faithful_iff_decagon_ties
#print axioms sample_starts
#print axioms sample_excluded
#print axioms alternating_excluded
LEAN
for module in TurnSkew TurnRecovery TurnSpacing TurnMasks TurnDecagon
do
  lake env leanchecker -v Proofs.$module
done
```
