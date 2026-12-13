# Reconstruction after a Laurent degree falls

**Lean-verified partial results.** Import
[`Proofs.CompassDescentCriterion`](../Proofs/CompassDescentCriterion.lean).
The main results are `Recover.unique`, `rebound_iff`, `kernel_located`
and the two equivalences with `survivor`. Neither alternative of
[the challenge](../Challenge.lean) is decided.

## Reading a walk

Use the [signed walk and column conventions](fold-compass-parity.md).
In particular \(G_i(s)=b^{-i}a^s b^i\), with \(s=\pm1\), and \(C(w)\)
is the last entry of the last column after exchanging generators.
Read a walk from right to left, starting at the empty word. Write
\[
  H_0(w)=\deg C(w),\qquad H_1(w)=\deg(z\overline{C(w)}).
\]
Here \(\bar z=z^{-1}\). Both heights are always integers. In the
oriented column \((x,y,c)\) at a nonempty suffix the invariant is
\[
 x\bar x + y\bar y + S c\bar c=S,\qquad S=-z-z^{-1}.
\]
Both \(x,y\) are divisible by \(B(0)\), which vanishes at \(-1\).
Specializing the invariant there rules out \(c=0\)
([`Orbit.ne`](../Proofs/CompassDescentHeight.lean)).

Say a step **holds** if neither height falls. At such a step the
leading terms of \(x,c\) are opposite at both ends. In the invariant
they cancel the highest possible term of \(y\bar y\). Thus the width
of a nonzero \(y\) is strictly less than \(H_0+H_1\).
This gives the two-ended uniqueness condition
[`Orbit.pair`](../Proofs/CompassDescentNarrow.lean) directly from
the last entry. In a reduced walk a step immediately after a hold
must increase at least one height strictly
([`escape`](../Proofs/CompassDescentPeak.lean)).

Suppose the step \(q\) holds on suffix \(v\), and adjoining \(p\)
makes end \(b\) fall. Call the observation at \(qv\) at this end \(c\),
its height \(h\), and the shifted incoming coordinate \(y\). With
\(P=1+z+z^{-1}\), the new observation is
\[
  D=(1+z)y+Pc=(1+z)(y+c)+z^{-1}c.
\]
Falling is equivalent to \(\deg(y+c)\le h-2\). The two letters have
the same sign, and the other end rises by **exactly one** with the
same leading coefficient ([`transfer`](../Proofs/CompassDescentTransfer.lean)
and [`other_agrees`](../Proofs/CompassDescentRemainder.lean)).
Consequently strict increase of width at every suffix is equivalent
to holding at every suffix, even if a single height sometimes stays
constant ([`ascent_iff`](../Proofs/CompassDescentWidth.lean)).
Both conditions imply reduction.

## When can the next step lower the opposite end?

Consider a reduced word \(rpqv\) under the assumptions above. For
like signs let
\[
  j=(-1)^b s_p (i_r-2i_p+i_q)
\]
where \(i_p\) is the level of \(p\) and \(s_p\) its sign. The
[reversal rule](../Proofs/CompassDescentRebound.lean) says that
\(r\) lowers end \(1-b\) if and only if

1. \(r,p,q\) have the same sign,
2. \(j=-1\), and
3. at end \(b\), the observation before \(q\) has **the same leading
   term** as the observation after \(q\), including the exponent.

For the proof put \(W=C_b(v)\) and write primes for quantities
at the other end. Normalize \(x,x'\) before the shift and \(y,y'\)
after the shift. The shift cancels out of the product \(yy'\).
Then \(W=(1+z)x+Pc\), and
\[
 xx'+yy'=(1+z^{-2})cc'+S.
\]
With \(E=x+c,\ E'=x'+c',\ F=y+c\), the identity
[`reciprocity`](../Proofs/CompassDescentReciprocity.lean) gives
\[
 c(zx'+D')+c'(W-c)
 =(1+z)(EE'+Fy'-S)-cE'+(z^{-1}-z^{-2})cc'.
\]
Every term on the right has degree at most \(h+h'-1\). This uses
\(h+h'\ge3\) from divisibility, as well as the strict bound on the
other end of \(y\). A loss at \(1-b\) first forces \(j=-1\) by
comparing the degree of the copied coordinate with that of \(D'\).
The remaining cancellation is now equivalent to
\(\deg(W-c)\le h-1\).

## Recovering signs as well as levels

[`Recover.unique`](../Proofs/CompassDescentRecover.lean) determines
a reduced walk from just the output column within either of the
following classes. Fix the end \(b\) allowed to fall, and fix one
mode for both words being compared.

* In strict mode, \(1-b\) must increase strictly at every step.
* In weak mode, it may also stay level, but on a fall at \(b\) require
  \(\deg(y+c)=h-2\). In other words exactly two initial terms cancel.

In both modes each fall at \(b\) must follow a hold at which the
leading term at \(b\) changed. To see why this works, adjoin the
inverse of a purported different first letter. If removing that
letter lowers \(1-b\), the reversal rule gives a contradiction. A
rival that held with equality at \(1-b\) would give a bridge as
described below. Weak mode excludes that bridge. When both first
letters hold, use the earlier two-ended uniqueness argument.
[`Recover.end_unique`](../Proofs/CompassDescentRecover.lean)
also recovers an arbitrary terminal power of the other free
generator from the matrix.

When the signs are already known, weak increase at just one end
suffices without any condition on the other end
([`Weak.decode`](../Proofs/CompassDescentDecode.lean)). In particular,
a collision of distinct [integer-index products](fold-compass-seven.md)
requires a double cancellation at each end, in one or the other list,
after passage to its stairs ([`path_drop`](../Proofs/CompassDescentLoss.lean)).

## Bridges really occur

A bridge has \(q\) holding and \(r\) nonincreasing at both ends.
[`bridge_iff`](../Proofs/CompassDescentClassify.lean) characterizes
it by like signs, \(j=-1\), and \(\deg(y+c)\le h-3\) at some end
\(b\). The intervening step \(p\) shifts the two heights by opposite
units, keeping width unchanged.

For a run \(q^N\), \(N\ge1\), the heights at the two ends are
\(N,N+1\). With a same-sign letter \(p\) and oriented shift
\((-1)^b s_p(i_p-i_q)=1\), the degree of \(y+c\) is just \(b+1\)
independently of \(N\). This follows by subtracting the flat and
contracting eigenforms ([`power_aux`](../Proofs/CompassDescentDefect.lean)).
Consequently

* the first strict fall occurs for \(N=3\),
* \(rpq^N\) has a bridge at this boundary exactly when \(N\ge4\),
  \(r=p\), the signs agree, and \(|i_p-i_q|=1\)
  ([`power_bridge_iff`](../Proofs/CompassDescentMatch.lean)),
* \(pq^N\) lies outside width growth but is recoverable in strict
  mode for every \(N\ge3\), and also in weak mode for \(N=3\)
  ([`beyond_growth`](../Proofs/CompassDescentExamples.lean)).

## Where a kernel word must turn

Take a reduced nonempty closed walk and find the **leftmost** letter
\(q\) holding on its suffix \(v\). Such a letter exists since the
rightmost letter raises both heights. The leftmost letter of the
whole walk lowers both by one by comparison with the inverse prefix.
By `escape` the next letter from the left cannot hold either.
Thus \(q\) has two letters \(r,p\) immediately to its left that both
fail to hold ([`closed_located`](../Proofs/CompassDescentClosed.lean)).

Let \(b\) be the end lowered by \(p\). The three possibilities in
[`second_loss`](../Proofs/CompassDescentChoices.lean) are

* a reversal as above,
* continued loss with equal signs, in which case the height change
  at \(p\) is \(j<0\) and its leading coefficient is preserved,
* continued loss with a sign change between \(r,p\). Put
  \(k=(-1)^b s_r(i_r-i_p)\). For \(k>0\) there is triple cancellation
  at \(p\). For \(k<0\) the height change at \(p\) is \(k-1\) and
  the leading coefficient changes sign.

In particular, if \(q\) strictly raised \(b\) and \(p\) lowered it
by one, three terms must cancel
([`choices.shallow`](../Proofs/CompassDescentCoefficient.lean)).
No cut of a kernel word can give two recoverable sides in a common
mode when one is read inversely ([`Recover.exclude`](../Proofs/CompassDescentCuts.lean)).

[`faithful_iff_survivor` and `unfaithful_iff_survivor`](../Proofs/CompassDescentCriterion.lean)
impose these restrictions in every Nielsen basis and conjugate
representable by a walk. They still require deciding whether
\(X_{10}\) can vanish on the resulting normalized candidates.
The power examples show why ruling out every local bridge would
fail. The outstanding problem is to control the sequence of later
losses, or produce a surviving word with the required zero.

All 34 `Proofs.CompassDescent` files passed individual Lean checks
and individual `leanchecker` replays. Axiom audits of the main
theorems reported only `propext`, `Classical.choice` and `Quot.sound`.
There was no full Comparator run or verdict.

[The one-ended pair test](fold-compass-leading.md) gives a different
way to recover unknown signs. When one end climbs strictly, it
characterizes local ambiguity by two coefficients at that end alone.
