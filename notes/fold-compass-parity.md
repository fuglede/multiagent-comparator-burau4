# Exact leading cancellation in signed level words

**Lean-verified partial results.** Import
[`Proofs.CompassParityFirst`](../Proofs/CompassParityFirst.lean).
The four-strand faithfulness question remains open here.

Use \(W=\rho\circ\mathrm{foldFree}\), with free generators \(a,b\).
Write \(G_i(k)=b^{-i}a^k b^i\). A walk \(w\) records a product \(Y(w)\)
of these letters with \(k=\pm1\), in written order. In Lean, `false`
denotes \(+1\) and `true` denotes \(-1\). The [column used for
reconstruction](fold-compass-balance.md) is the last column of
\(X(\eta Y(w))\), where \(X\) uses \(t=-z\) and \(\eta\) exchanges
\(a,b\). Call its last entry \(C(w)\). Equal \(W\)-images give equal
columns by `Balance.output_equal`.

## What the scan proves

[`succeeds_iff`](../Proofs/CompassParityClimb.lean) is an exact test
for strict increase at every suffix. Start at the empty word and read
right to left. At the upper end use \(\deg C\), and at the lower end
use \(\deg(z\overline C)\), where the bar replaces \(z\) by \(z^{-1}\).
Degree of zero is \(-\infty\).

* At **one fixed end**, among words with a given sign sequence that
  pass the test, the column determines every level
  ([`signs_unique`](../Proofs/CompassParitySigns.lean)).
* If **both ends** pass, the matrix determines the entire word among
  all such words, including the signs. Even reduction is automatic
  ([`exact_unique`](../Proofs/CompassParityExact.lean)).
* If a nonempty reduced word has \(W(Y(w))=1\), each end has a first
  failure. It is an exact cancellation of two nonzero leading terms
  **between like signs**. Every shorter suffix at this first loss has
  passed ([`kernel_loss`](../Proofs/CompassParityFirst.lean)).
* A stronger test applies to every cut of a kernel word. Read around
  the circle from the cut in both directions, inverting signs when
  reading backwards. At either fixed Laurent end the successful portions
  cannot share even one letter ([`overlap`](../Proofs/CompassParityOverlap.lean)).

For the last result, write \(w=u\,p\,v\) with \(p\) a single letter.
If \(W(Y(w))=1\), then \(C(pv)=C(u^{-1})\) and
\(C(v)=C(p^{-1}u^{-1})\). Success on \(pv\) gives a strict increase
from \(v\) to \(pv\). Success on \(p^{-1}u^{-1}\) gives the opposite
strict inequality. This argument needs neither free reduction nor a
bound on the number of turns.

## The recurrence

Orient the first two entries as in
[`frontCol`](../Proofs/CompassBalanceHead.lean) at the current letter.
At either end write the oriented column as \((x,y,c)\).
The test maintains the leading terms
\[
             x\sim -az^h,\qquad c\sim az^h,\qquad y\sim bz^i
\]
with \(a\ne0\). A zero \(b\) denotes the zero polynomial \(y\).
The first letter initializes \(a=1,b=0\) at height 1 above and 2 below.
For a new level \(j\) with sign \(\epsilon=\pm1\) and old level \(l\),
set \(k=\epsilon(j-l)\) above, negating this shift below.

| Transition | Entry \(y_*\) used for the refresh | New copied entry |
| --- | --- | --- |
| Same sign | \(z^k y\) | \(z^{-k}x\) |
| Sign change | \(z^k x\) | \(z^{-k}y\) |

Take the larger leading term of \(c,y_*\) by degree, adding coefficients
at equality. Increase its degree by one to get the next term of \(c\).
The scan stops precisely when the predicted coefficient is zero.
In that case [`tie.decrease`](../Proofs/CompassParityCancellation.lean)
bounds the new degree by the previous one, using the next coefficient
of the Laurent sum. The two scans use a constant number of integers and
a linear number of updates. This counts arithmetic operations, with
no fixed bound on the size of the integers.

For example, the levels \(11,6,2,0,0\) with all signs positive give
successive upper coefficients \(1,1,-1,-2,-1\). The last two
updates include a reinforcing tie and an opposing tie. Both survive.
The degree-only test stops earlier. This is checked in
[`CompassParityWidths`](../Proofs/CompassParityWidths.lean).

```lean
import Proofs.CompassParityFirst
open Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

#eval report false (11,false) [(6,false),(2,false),(0,false),(0,false)]
-- c has height 6 and coefficient -1. The copied term has height 0 and coefficient 2.
#eval complete ties              -- true
#eval checkPath false [0,0,1]    -- false
#eval checkPath true [0,0,1]     -- true
```

## Parity rules and a free monoid

A simple sufficient condition is available without evaluating any
leading coefficients. Fix a parity \(t\). Require each level difference
between like signs to be congruent to \(t\) modulo two and every
difference between unlike signs to be odd. Then the word is readable
in the sense of `Balance.Readable`. Indeed when \(y\ne0\) the sign of
\(ab\) is positive exactly when \(i-h\equiv t\pmod2\). At a same-sign
tie that forces reinforcement. A sign change with odd displacement
preserves the sign rule at each end. See
[`Signed.straight`](../Proofs/CompassParityStraight.lean) and
[`Signed.switch`](../Proofs/CompassParitySwitch.lean).

[`RegularWalk.end_unique`](../Proofs/CompassParityAlphabet.lean) allows
the two words being compared to use different parities. It also recovers
an arbitrary extra terminal \(b^n\). One consequence, `infinite_monoid`,
is that the matrices
\[
           W(G_i((-1)^i)),\qquad i\in\mathbb Z,
\]
generate a free monoid on that alphabet. Any finite list of indices
is allowed, including repetitions.

For **each** parity choice there must be at least four violations
around a nontrivial kernel word, including its closing link.
For \(t=1\) these are exactly the even level differences. For \(t=0\)
they are changes of the parity of the level plus the sign bit.
Two bad links could be cut away, leaving two readable arcs. The same
holds with fewer bad links. The cyclic count is even by telescoping
and evenness of the word length. See
[`four`](../Proofs/CompassParityEven.lean).

## Positive products and unit sums

Consider the [integer-index products](fold-compass-seven.md)
`Seven.pathM`. A jump is the **next index minus the current one**.
[`both_units`](../Proofs/CompassParityUnits.lean) proves that in any
collision of distinct lists, for each \(t\in\{1,-1\}\) there must be
two jumps in one list at positions of opposite parity with sum \(t\).
The list may depend on \(t\). In particular the matrix determines the
list in each of the following classes, with no length bound.

* All weakly increasing lists, or all weakly decreasing lists.
* Lists in which all jumps have the same parity. This parity may
  vary between lists.
* Lists whose entries are congruent modulo some \(m\ge2\), with
  \(m\) and the residue chosen independently for each list.

For the proof use [`stair_eq`](../Proofs/CompassParityAscent.lean).
It transfers a collision to two all-negative walks whose level at
an index \(i\) is \(i+2\sum p\) with \(p\) the remaining suffix.
The shift for consecutive indices \(i,j\) is therefore \(-(i+j)\)
at the upper end. In the suffix beginning at \(j\), store one earlier
jump \(d\) and a sign bit when \(y\ne0\). The two possibilities for its
height relative to \(c\) are
\[
       2j+d-1 \quad(ab<0),\qquad 2j-d\quad(ab>0).
\]
Put \(D=j-i\). In the negative case only \(D+d=1\) can be a
destructive tie. If \(D+d>1\), keep \(d\) and change to positive.
In the positive case keep \(d\) and change to negative if \(d<D\).
In all other continuing cases reset to \(D\) with negative sign.
After a reset the old jump can be in a negative state again only
after an even number of sign flips. This gives the opposite-parity
condition. Negating the indices gives the other Laurent end. See
[`Memory.advance`](../Proofs/CompassParityMemory.lean),
[`state_jump`](../Proofs/CompassParityJumps.lean) and
[`ClearAt.unique`](../Proofs/CompassParityRecover.lean).
The exact coefficient test can continue even when the sign test
stops. [`path_loss`](../Proofs/CompassParityFirst.lean) supplies a
genuine leading cancellation at each end in any collision.

For the binary monoid `Heights.positive`, count the false letters
between consecutive true letters. If these counts have a single
parity within each word, equality of matrices forces equality of words
([`Gaps.unique`](../Proofs/CompassParityBinary.lean)). The two words
may choose different parities. `four_tests` also applies the two
sign scans after reversal, letter exchange, and both operations.

## Relation to the challenge

[`faithful_iff_test` and `unfaithful_iff_test`](../Proofs/CompassParityWitness.lean)
retain the [single-entry question](fold-compass-gate.md) on the
narrower class `Test`. A hypothetical witness has to meet the cyclic
parity counts and the scan restrictions after every Nielsen change
of basis and conjugation whenever written as a level word.
A stopped scan certifies a local cancellation. It does not imply
a kernel element. For example `[0,0,1]` above fails at one end and
passes at the other. The remaining problem is to rule out all the
exceptional zeros or construct one.

All 30 `Proofs.CompassParity` modules passed individual Lean checks
and individual `leanchecker` replays. The audited theorems, including
the two challenge equivalences, depend only on allowed axioms
(`propext`, `Classical.choice` and `Quot.sound`). There was no
full Comparator run or verdict.

[Reconstruction after a degree falls](fold-compass-descent.md)
extends the scan through constant degrees and isolated losses. It
also classifies reversals by comparing leading terms at opposite ends.
