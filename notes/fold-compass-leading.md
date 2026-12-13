# A one-ended test for recovering unknown signs

**Lean-verified partial result.** Import
[`Proofs.CompassLeadingCut`](../Proofs/CompassLeadingCut.lean).
Use the namespace `Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading`.
The walk, last column and Laurent ends follow the
[earlier scan](fold-compass-parity.md).

Fix **one** end \(b\). Suppose a walk \(v\) passes the test below.
If \(w\) climbs strictly at that end and the two output columns
agree, then \(v=w\). The signs in \(w\) may be arbitrary, and \(w\)
only needs the original `Parity.succeeds` test.
See [`scan_unique`](../Proofs/CompassLeadingScan.lean) and
[`distinct.end_unique`](../Proofs/CompassLeadingAmbiguity.lean),
which includes an arbitrary terminal power of the other generator
when the matrices agree.

## Two coefficients distinguish candidate signs

Write \(J(v)\) for the leading coefficient of the scalar observation
at end \(b\) and the coefficient one degree below it, including a zero
second coefficient. Heights are **ignored** in this comparison.

Read the signed letters from right to left. Start with no pair saved.
When prepending \(p\) to \(qv\), save \(J(qv)\) if the two signs agree.
If they differ, keep the old saved pair. Require strict increase of
height, and require the current \(J\) to differ from the saved pair,
after each step.

Here is why this particular comparison works. In the oriented column
\((x,y,c)\) at a strictly rising step, \(x\) has top pair \(-J\).
Indeed the inverse letter strictly lowers the height, so \(x+c\)
loses two terms by the [drop criterion](fold-compass-descent.md).
The next \(y\) is a monomial shift of this \(x\) when the signs agree,
and of the old \(y\) otherwise. Thus \(y\) is zero when there is no
saved pair, and otherwise its top pair is the negative of that pair
([`copy_pair`](../Proofs/CompassLeadingCopy.lean)).

The inverse head always lowers the height. A different letter which
also lowers it must use \(y\) in place of \(x\). Its level must align
the leading positions of \(y,c\), and the top two coefficients must
cancel. Conversely every integral shift occurs at some level.
Hence a second choice exists **exactly** upon a repetition of the
saved pair ([`repeated_iff` and `single_iff`](../Proofs/CompassLeadingConverse.lean)).
This is a local ambiguity. It need not extend to an entire second walk.

## Integer implementation

[`passes`](../Proofs/CompassLeadingScan.lean) needs two triples
\((h,a,m)\), one each for \(c,y\). A triple records the height and
the two highest coefficients. A zero first coefficient denotes an
absent coordinate. Start at the first letter with \(c=(1+b,1,1)\)
and \(y=(0,0,0)\), interpreting the Boolean \(b\) as 0 or 1.

* Infer \(x\) by negating both coefficients of \(c\).
* With oriented displacement \(k=(-1)^b s_p(i_p-i_q)\), use \(y\)
  for like signs and \(x\) for unlike signs. Shift that input by
  \(k\) and the other by \(-k\). The other becomes the new \(y\).
* Align the input and \(c\) at their larger occupied height \(H\).
  Denote their two coefficient pairs there by \((a,m),(d,n)\),
  padding with zeros. The new \(c\) triple is
  \((H+1,a+d,m+a+n+d)\). Reject a vanishing \(a+d\).
* Reject if the two triples have opposite coefficient pairs.

There is one update per letter with unbounded integer arithmetic.
[`passes_iff`](../Proofs/CompassLeadingScan.lean) proves equivalence
with the preceding definition using the actual Laurent entry.

For example, the positive levels \(1,0,0\) in written order give
\(c=(4,1,3)\), \(y=(4,-1,-2)\) at the lower end. This passes even
though the upper end fails the original strict test. Prepend any
sequence of sign changes with unequal successive levels, including
the join, and the same two conclusions persist
([`one_end`](../Proofs/CompassLeadingAlternating.lean)).
The reason is that \(a=\pm1\) and \(a m>|y.m|\) persist under every
such change ([`margin.reverse`](../Proofs/CompassLeadingSwitch.lean)).

## Kernel consequence

For a cut \(uv\) of a nontrivial kernel word, \(u\) cannot pass
while the reversed, sign-inverted \(v\) climbs at that end.
If both arcs climb, after deleting their common prefix the first
different signs must both repeat the **same** saved pair
([`cannot_meet` and `first_difference`](../Proofs/CompassLeadingCut.lean)).
Handling such repetitions and walks which stop climbing remains
necessary for this approach to faithfulness.

All 11 `Proofs.CompassLeading` modules passed individual Lean checks
and separate `leanchecker` replays. Axiom audits of the main results
reported only `propext`, `Classical.choice` and `Quot.sound`. No full
Comparator run or verdict is claimed.

[Comparing how many coefficients cancel](fold-compass-gap-order.md)
resolves repetitions throughout runs of unit gains. The extended
integer scan also allows larger gains.
