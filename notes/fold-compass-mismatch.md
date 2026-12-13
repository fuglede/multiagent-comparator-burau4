# A coefficient obstruction at arbitrary depth

**Lean-verified partial result.** Import
[`Proofs.CompassMismatchCriterion`](../Proofs/CompassMismatchCriterion.lean).
The namespace is `Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch`.
The end \(b\), observed height, unit words and strict words follow the
[depth scan](fold-compass-continuation.md).

## The obstruction

Use the oriented input \((X,I,c)\) of the proposed decreasing step
\(p\) from a nonempty word \(qw\). Suppose
\[
 c=a z^h+\cdots,\qquad E=I+c=t z^j+\cdots,\qquad
 \deg(z^k X+c)\le j+1
\]
for some integer \(k\), with \(a,t\ne 0\). The step decreases
height exactly when \(j\le h-2\). Suppose the word \(pqw\) is
reduced and the step decreases height.

If **\(|t|\ne |a|\)**, the resulting column cannot equal the
output of **any** strictly rising word at this end. This includes
the empty word. See [`Control.exclude`](../Proofs/CompassMismatchExclude.lean).
The hypotheses involve the current column and the proposed step.
No growth assumptions on the earlier steps of \(qw\) are needed.

Here is why the whole branch can be excluded. Write \((x',y',c')\)
for the result in its new frame. The update gives
\[
 \begin{aligned}
 c' &= z^{-1}c+(1+z)E,\\
 zx'+c' &= -z^2 E,\\
 z^{k-1}y'+c' &= z^{-1}(z^kX+c)+(1+z)E .
 \end{aligned}
\]
The mismatch prevents cancellation in the first equation at
\(j=h-2\). Thus the height drops by exactly one. Also \(y'=X\)
cannot vanish because \(j+1<h\), excluding the empty column.
In the last equation the first term has degree at most \(j\).
Consequently the two new errors have leading terms
\(-t z^{j+2}\) and \(t z^{j+1}\) respectively
([`Control.active` and `Control.other`](../Proofs/CompassMismatchPair.lean)).

A further reduced decreasing step must select one of these two
errors. For like signs the shift is forced by the degree of \(X\).
For a change of sign, the switch criterion forces shift \(1\)
since \(\deg(z^3 E+c)<h\) would require \(t=-a\).
The selected error needs at least two cancelled terms, so the
original depth was at least four. Thus \(c'\) still leads with
\(a\). The unused error satisfies the required degree bound since
the two degrees differ by one. The new coefficient is either
\(t\) or \(-t\), and the mismatch persists
([`Control.same` and `Control.turn`](../Proofs/CompassMismatchAdvance.lean)).
Induction strips each letter of a putative strict competitor by
prepending its inverse. Reaching the empty column is impossible.

## Application to unit words

At a unit word the alternative decreasing step must align
\(z^s y\) with \(c\). The coefficient \(t\) of the first unmatched
term is positive and \(a=1\). The unused error \(x+c\) has degree
at most \(j-2\). The obstruction therefore forces **\(t=1\)** for
any different first letter of a strict competitor
([`must_be_one`](../Proofs/CompassMismatchExclude.lean)).

[`Mismatch.check`](../Proofs/CompassMismatchScan.lean) adds one
integer \(t\) to the earlier scan. Initialize it to one. With \(m\)
the old number of matches, \(s\) the old shift, and \(k\) the
oriented displacement, the exact [update](../Proofs/CompassMismatchWeight.lean)
is as follows.

* Like signs keep \(t\) if \(1+k=s\), otherwise set \(t=1\).
* A sign change keeps \(t\) if \(k=-1\) or \(m=0\). Otherwise
  increment \(t\) if \(m=1\), and set \(t=1\) if \(m>1\).

Require unit growth throughout. At each suffix require at least
one of \(m\le4\), \(t\ne1\), or at most one letter of some sign.
The [decoder](../Proofs/CompassMismatchDecode.lean) proves uniqueness
against arbitrary strict words at that end (`unique`) and excludes
kernel cuts with such an inverse arc (`no_cut`).

For \(N\ge1\) take two positive letters at level 0 followed **in
reading order** by negative letters at levels \(2,3,\ldots,N+1\).
At the upper end the final counter has \(s=0,m=N,t=2\).
Every member passes. The previous depth-and-count test fails
for all \(N\ge5\). See [`staircase`, `stairs_unique` and
`depth_only_fails`](../Proofs/CompassMismatchFamily.lean).

## A necessary local condition for every reduced kernel word

There is a way to use the mismatch even when no entire arc passes
the unit test. For each end separately, take the longest final
stretch of strictly decreasing heights, reading from right to left.
There is at least one such step by `closed_start`. The very first
step from the empty word always rises. Thus there is a cut
\(w=u\,p\,q\,v\) with
\[
 H(v)\le H(qv)>H(pqv)
\]
and all steps along \(u\) continuing to decrease. By reflection in
a kernel word, the inverse of \(u\) is strict and has the same
column as \(pqv\). The adjacent signs of \(p,q\) agree by reduction
and the preceding nondecrease.
See [`terminal`](../Proofs/CompassMismatchTerminal.lean).

At this peak write \(c=C_b(qv)\), let \(x\) be the active entry in
the frame of \(q\), and use \(E=I+c\) for the next step \(p\).
This error is [nonzero](../Proofs/CompassMismatchNonzero.lean) by
specialization at \(-1\). With \(j=\deg E\), we have \(j\le H(qv)-2\)
and at least one of the following must hold.

* The leading coefficients of \(E,c\) have equal absolute value.
* \(\deg(x+c)\ge j+2\).

Indeed when both fail, shifting the passive input back to \(x\)
gives the bound required by `Control.exclude`. This contradicts
the strict inverse of \(u\). See
[`kernel_peak`](../Proofs/CompassMismatchPeak.lean).

The [challenge reduction](../Proofs/CompassMismatchCriterion.lean)
adds this condition at both ends, together with the cut tests,
in all Nielsen coordinates and conjugates represented by a walk.
`faithful_iff_candidate` and `unfaithful_iff_candidate` prove the
equivalences with the corresponding targets. They leave the
vanishing question for the remaining candidates unresolved.

All twelve `CompassMismatch` modules passed individual Lean checks
and separate `leanchecker` replays. The audited theorems use only
`propext`, `Classical.choice` and `Quot.sound`. No Comparator
verdict is claimed.

[Coefficient constraints on a return](fold-compass-return.md)
treat equal leading coefficients using the next two terms and give
an additional scan using one remembered displacement.
