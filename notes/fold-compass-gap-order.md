# Comparing how many coefficients cancel

**Lean-verified partial results.** Import
[`Proofs.CompassGapOrderCut`](../Proofs/CompassGapOrderCut.lean).
The main results are `UnitRise.uniform.unique`, `GapOrder.acceptsWalk.unique`
and `GapOrder.jump_passes`. The four-strand question remains open here.

As in the [one-ended scan](fold-compass-leading.md), read a signed walk
from right to left. At a fixed Laurent end \(b\), write \(H\) for the
height of the observation, and call \(H(w)-H([])\) its gain.
In the following results the observation must rise **strictly** at each
step. A word with this property passes `Parity.succeeds`.

## Counting signs from the column

Set \(s=\#(+)-\#(-)\), with `false` marking a positive letter. At \(z=1\)
the output column is exactly
\[
 (-2s(s+1),-2s(s-1),1+2s^2)^t .
\]
Thus the difference of the first two entries determines \(s\)
([`charge_eq`](../Proofs/CompassExcessCharge.lean)). Fix a preferred
sign \(\epsilon=\pm1\). If \(N\) is the number of letters of the other
sign and \(g_i\) are the gains at individual steps, then
\[
 H(w)-H([])-\epsilon s=2N+\sum_i(g_i-1).
\]
Every term on the right is nonnegative. If the left side is less
than two, every letter has the preferred sign. This works at any suffix.
It resolves a repeated leading pair even against a competing word that
only passes the original strict scan
([`clear.unique`](../Proofs/CompassExcessResolve.lean)).

In particular, at each end a run of identical letters has a locally
ambiguous first letter as soon as its length reaches three. Nevertheless
the column determines the entire run among **all** strictly rising words
at that end ([`power_ambiguity` and `power_unique`](../Proofs/CompassExcessPowers.lean)).

## A deeper comparison at unit increases

Suppose \(H\) rises by exactly one at every step. Equivalently a
strictly rising word has total gain equal to its length. The column
then determines the whole word in this class, including the signs.
A different strictly rising word with the same column would have to
be shorter ([`uniform.longest`](../Proofs/CompassUnitUnique.lean)).

Here is the key comparison. In the oriented column \((x,y,c)\) at
a nonempty suffix of height \(h\), the letters of opposite signs
test different coordinates. The correct sign uses \(x\). For **every**
integer \(k\) there is a finite \(j\) with
\[
 \deg(z^k y+c)=j,\qquad \deg(x+c)\le j-2 .
\]
Thus \(x+c\) cancels at least two more terms, even if the first
two coefficients alone cannot distinguish the signs.
Opposite first signs would give both strict inequalities in reverse
order, since changing the sign interchanges the coordinates up to
opposite monomial shifts ([`Gap.conflict`](../Proofs/CompassGapOrderGap.lean)).
The first level is then unique by the
[earlier one-ended argument](fold-compass-descent.md).

To prove the comparison, shift \(y\) by \(z^s\) so its leading
term is \(-z^h\), unless it vanishes. The unit-step invariant has
\(c\) monic, \(z^s y+c\) of degree \(j\) with **positive** leading
coefficient, and \(\deg(x+c)\le j-2\). Other alignments only
increase the degree of the first sum.
For the shifted input \(I\) to a step, put \(F=zI+c\). The exact
[update identities](../Proofs/CompassUnitDefect.lean) are
\[
 c_{\rm new}=zc+(1+z^{-1})F,\qquad
 x_{\rm new}+c_{\rm new}=-z^{-2}F .
\]
A unit gain requires \(\deg I<h\), since a tie would cancel and
a dominant input would give a larger gain.

* For equal successive signs, \(F\) either has degree \(h\) with
  positive leading coefficient or equals \(z^s y+c\).
  The new inactive sum is \(z(x+c)+(1+z^{-1})F\). Its second
  summand dominates.
* For different signs, \(F\) either has degree \(h\) with positive
  leading coefficient or equals \(x+c\). Now the new inactive sum
  is \(z(z^s y+c)+(1+z^{-1})F\). When the terms tie, positivity
  prevents cancellation.

See [`Shape.straight` and `Shape.switched`](../Proofs/CompassUnitAdvance.lean).
The two-term difference in the invariant is what makes the first
comparison strict.

## The extended scan

[`GapOrder.check`](../Proofs/CompassGapOrderScan.lean) uses the same
two integer triples as `Leading.passes`. At each update require a
nonzero new leading coefficient for \(c\) and at least one of the
following conditions.

* The leading coefficients of the updated \(c,y\) are not opposites.
* The sign changes with oriented displacement \(-1\).
* The gain is one, and either the signs agree or the updated pair
  of \(c\) differs from the negated pair of \(y\).

The first condition reestablishes the comparison using just the
leading coefficient ([`reset`](../Proofs/CompassGapOrderReset.lean)).
The other two propagate it, including through repeated pairs
([`Gap.straight` and `Gap.switch`](../Proofs/CompassGapOrderStraight.lean)).
This is a sufficient test. It accepts all unit runs and **every**
strictly rising one-letter extension of a unit run, whatever the
size of the last gain ([`jump_passes`](../Proofs/CompassGapOrderJump.lean)).

The [combined decoder](../Proofs/CompassGapOrderDecode.lean) allows
switching tests at every suffix. Each step must have either the
degree comparison or the following property. If a pair repeats,
the signed count resolves it. Both words being compared must satisfy
this combined condition at the same end. The individual choices of
test need not agree. A nontrivial kernel word therefore cannot split
into two such arcs with one read inversely
([`no_cut`](../Proofs/CompassGapOrderCut.lean)).

The 4 `CompassExcess`, 8 `CompassUnit` and 9 `CompassGapOrder`
modules through `Cut` passed individual Lean checks and individual
`leanchecker` replays. Axiom audits of the main results reported
only `propext`, `Classical.choice` and `Quot.sound`. No Comparator
verdict is claimed.

[How long can a wrong descent last?](fold-compass-continuation.md)
gives an exact height profile for a family of arbitrarily long false
branches and a one-pass uniqueness test against strict competitors.
