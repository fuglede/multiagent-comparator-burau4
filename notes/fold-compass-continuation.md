# How long can a wrong descent last?

**Lean-verified partial results.** Import
[`Proofs.CompassDepthBoundary`](../Proofs/CompassDepthBoundary.lean).
The namespaces `Continuation` and `DepthScan` are under
`Burau4.Compass.Signal.Band.Spectrum.Incidence`.
Notation follows the [coefficient comparison](fold-compass-gap-order.md).
The four-strand question remains open here.

Fix either end \(b\). A strict word has strictly increasing observed
height when the letters are read from right to left. A unit word
increases by exactly one each time. We want to recover a unit word
from its output column, allowing **any strict word at that end** as
competitor.

## A necessary condition at the first difference

Delete the common prefix. Suppose two different heads give equal
columns, the first word is unit, and the second is strict. At the
current unit word write \(h=\deg c\) in its oriented column
\((x,y,c)\). Align \(z^s y\) with \(c\) in degree and put
\[
 j=\deg(z^s y+c),\qquad m=h-j .
\]
When \(y=0\) set \(m=0\). The first run of the competing word
has some length \(r\ge 1\). Lean proves all of the following.

* This run ends in a change of sign, so the competitor contains
  both signs. The cancellation count satisfies **\(m\ge 2r+3\)**.
* The unit word has strictly more letters of **each** sign than
  the competitor. In particular it has at least two of each.
  Indeed the signed counts agree, and the unit word is strictly
  longer by [`uniform.longest`](../Proofs/CompassUnitUnique.lean).

See [`LocalShape.bound`](../Proofs/CompassContinuationRun.lean),
[`shortage`](../Proofs/CompassContinuationBudget.lean) and
[`competitor`](../Proofs/CompassDepthRead.lean). These statements
concern the suffixes **after** deleting the common prefix.

## The recurrence

Prepend \(p\) to \(qw\). Write \(I\) for the incoming coordinate,
\(E=I+c\), and \(c',x'\) for the new entries. The exact identities
in [`Errors`](../Proofs/CompassContinuationErrors.lean) are
\[
 c'=z^{-1}c+(1+z)E,\qquad zx'+c'=-z^2 E.
\]
A descent requires \(\deg E\le h-2\). For a reduced pair of
consecutive descents after a strict rise, the
[second descent criterion](../Proofs/CompassContinuationClassify.lean)
has two cases. It applies provided neither \(z^2E+c\) nor \(z^3E+c\)
has degree below \(h\).

* Keeping the sign requires a second difference of levels with
  oriented value \(-1\), and \(\deg E\le h-4\).
* Changing sign requires oriented displacement \(1\), and
  \(\deg E\le h-5\).

Both conditions are sufficient in their respective cases. The
exceptions cannot occur on a first wrong descent from a unit word.
Here \(E=z^s y+c\) and its leading coefficient is positive, as is
that of \(c\).

At the start of this wrong branch take \(k=0\). We have
\(\deg(z^k x+c)\le j+1\), actually at most \(j-2\).
A further descent with the same sign forces oriented second
difference \(k-1\). The next input error is then
\[
 E'=(1+z)E+z^{-1}(z^k x+c).
\]
Its degree is \(j+1\) and its leading coefficient is positive.
Now take \(k'=1\). The identity for \(x'\) gives the bound on
\(z^{k'}x'+c'\) needed to repeat the argument. Each strict
decrease of this kind reduces the available depth by two.
The output cannot be the empty column since \(zx'=-z^2E-c'\)
is nonzero. A [sign change](../Proofs/CompassContinuationExit.lean)
needs five remaining terms before the last same-sign step.
After \(r-1\) such steps this gives \(m\ge 2r+3\).

## No fixed number of decreasing steps suffices

The same recurrence gives an exact formula even after the
decreases end. Choose a first level aligning the error, decrease
the oriented displacement by one, and keep that new displacement
fixed thereafter. All signs are the same along these prepended
letters. After \(i\) steps the height is
\[
 H_i=\max(j+i,h-i).
\]
See [`Ray.profile`](../Proofs/CompassContinuationLine.lean).
The proof uses positivity when the two terms tie.

For \(n\ge2\) take \(q^{n+1}\) and prepend \(i\) copies of the
same-sign letter \(p\) at oriented displacement \(1\) from \(q\).
Then \(H_i=H([])+1+\max(i,n-i)\). With \(n=2d\) there are
exactly \(d\) consecutive strict decreases. Yet **no strict
competitor** beginning with the inverse of \(p\) gives the same
column ([`arbitrarily_long`](../Proofs/CompassContinuationValley.lean)).
The [exact second-step alternatives](../Proofs/CompassContinuationPowers.lean)
are another \(p\) when \(n\ge4\), or the inverse of \(q\)
when \(n\ge5\).

## Testing the criterion with integers

[`DepthScan.compute`](../Proofs/CompassDepthUnit.lean) starts at
the last letter with \((s,m)=(0,0)\). For an incoming letter \(p\)
and old head \(q\), let \(k\) be the displacement \(p_1-q_1\)
multiplied by the sign of \(p\) and by \((-1)^b\).

| Signs | Require | Next \(s\) | Next \(m\) |
| --- | --- | --- | --- |
| Same | \(m=0\) or \(k<s\) | \(1+k\) | \(m+1\) if \(1+k=s\), otherwise \(1\) |
| Different | \(k<0\) | \(1+s+k\) | \(m\) if \(k=-1\), otherwise \(\min(m,1)\) |

[`unit_iff` and `exact_depth`](../Proofs/CompassDepthRead.lean)
prove that success is equivalent to unit growth and give the
exact cancellation depth for every shift. At depth zero the shift
has no significance.

[`DepthScan.passes`](../Proofs/CompassDepthCheck.lean) additionally
counts each sign. At every suffix require either \(m\le4\) or at
most one occurrence of some sign. The result is a sufficient test.
It certifies uniqueness among strict words and rules out a nontrivial
kernel cut if the opposite arc, read inversely, is strict at the
same end (`unique` and `no_cut`).

For example, two negative letters at level 1 followed in written
order by four positive letters at level 0 pass at \(b=\mathrm{false}\).
The earlier leading-pair test fails, and a wrong branch really
does descend twice. A fifth positive letter takes the count to five
and the sufficient test rejects. This rejection does not establish
a collision. See [`Boundary`](../Proofs/CompassDepthBoundary.lean).

All 14 `CompassContinuation` modules and 6 `CompassDepth` modules
through `Boundary` passed individual Lean checks and separate
`leanchecker` replays. Axiom audits of the main results reported
only `propext`, `Classical.choice` and `Quot.sound` or a subset.
No Comparator verdict is claimed.

[A coefficient obstruction at arbitrary depth](fold-compass-mismatch.md)
uses the first unmatched coefficient to exclude entire branches,
including ones which change sign.
