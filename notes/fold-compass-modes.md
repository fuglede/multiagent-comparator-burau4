# Free triples from isolated pairs of levels

**Lean-verified partial result.** Import
[`Proofs.CompassModesTriple`](../Proofs/CompassModesTriple.lean) and open
`Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes`. Write \(a,b\) for the
[folding generators](fold-to-free-group.md), \(W=\rho\circ\mathrm{foldFree}\),
and \(G_i(k)=b^{-i}a^k b^i\).

## Theorems

* `free_three_for` gives a free triple for every integer \(m\ge5\)
  \[
     W(a^4),\quad W(b^{-2}a^4 b^2),\quad W(b^m).
  \]
  `triple` allows the two fourth powers to be replaced by any nonzero
  powers with a common divisor \(q\ge4\).
* [`Clusters.injective`](../Proofs/CompassModesFamily.lean) gives a free
  family \(W(G_{r(d)}(u(d)))\) on any index type. Distinct indices have
  level distance at least two, and each level has at most one neighbor
  at distance two. Each exponent is nonzero and has a chosen divisor
  \(q\ge4\). Only neighbors at distance two must use the same divisor.
  [`paired_family`](../Proofs/CompassModesPairs.lean) takes the levels
  \(6j,6j+2\) for all integers \(j\). This allows arbitrarily many
  visits to different pairs, in two residue classes modulo three.
* [`Path.off_axis`](../Proofs/CompassModesPath.lean) detects individual
  nonempty products even against \(W(b^t)\) for any integer \(t\).
  The distance and divisor rules only have to hold on consecutive factors. Two
  successive jumps of size two must return to the original level.
  The list of levels need not lie in a fixed family of isolated pairs.

## Why the exceptional jump can repeat

Use the [oriented last column](fold-compass-balance.md) \(v=(x,y,c)\)
at the leading level. In the normalized Laurent variable \(z\) put
\(s=z^{-1}, U=1+s, V=1+s^2, D=(1-s)^2\). The three
[eigenforms](../Proofs/CompassIncidenceForms.lean) are
\[
 P=x+zy+(z+s)c,\qquad F=x+y+Uc,\qquad M=x+sy+Vc .
\]
An oriented power of length \(n\) multiplies them by \(z^n,1,s^n\)
respectively. Let \(p,f\) be the upper degrees of \(P,F\), with nonzero
leading coefficients \(a_0,b_0\), and assume \(\deg M\le f-3\).
For \(g=p-f\), \(A=z^{-g}P\) and the current divisor \(q\), impose one of
these alternatives.

| \(g\bmod q\) | Additional condition |
| --- | --- |
| 0 | \(a_0 b_0>0\) |
| 2 | \(a_0 b_0<0\) |
| 1 | \(A+F\) and \(A-VF\) both have degree at least \(f-2\) |

[`Frame.bounds`](../Proofs/CompassModesBounds.lean) proves that \(x,y\)
are nonzero, their degrees differ by at most two and \(c\) lies at
most one degree above each. The identities
\[
 Dx=VF-sP-sM,\qquad Dy=VF-s^2P-M,\qquad
 D(x+c)=(s^2-s)F+(1-s)M
\]
explain the two possible ties. At \(g=2\) the coefficient of \(Dy\)
is \(b_0-a_0\), of the same sign as \(b_0\). At \(g=1\) the bound
on \(A-VF\) limits cancellation in \(Dx\).

A sign change with oriented jump \(-2\) first sends the column to
\(v'=(z^2y,s^2x,c)\). Write \(P',F',M'\) for its forms **before**
applying the next power. The crucial zero in the transition matrix
removes \(P\) entirely from \(P'\). In particular
\[
 s^2P'=UVF-s(1+z+s)M .
\]
The term \(z^2y\) dominates \(F'\). Hence after a power of length
\(n\ge4\) divisible by \(q\) the new gap is \(n\) when \(g\le2\),
and \(n+2-g\) otherwise. In the latter case the leading pair becomes
\((b_0,-a_0)\), exactly interchanging residue classes zero and two.

When residue one needs to propagate, \(g\ge5\) since \(q\ge4\).
[`flat_err`](../Proofs/CompassModesSwitch.lean) gives
\(z^{-g}F'=-UA\) up to terms of degree at most \(f-3\).
After rescaling both new comparisons by \(z^{-g}\), they become
\[
  U(VF-A),\qquad UV(F+A)
\]
to the same accuracy. Thus they exchange roles, and the bound on the
error is strict enough to preserve both. This is the induction in
[`Active.switch`](../Proofs/CompassModesRun.lean). It allows arbitrary
changes of power length, including a much shorter power following a long one.

## From columns to a free group

[`Relay.advance`](../Proofs/CompassModesRelay.lean) remembers the previous
oriented jump. After a jump of \(+2\) it retains a large gap. After a
jump of \(-2\) it retains the residue conditions. At distance at least
three it gets both with any valid new divisor. The return rule ensures
that the available condition always suffices
for the next jump. The initial column satisfies both after its first power.
The resulting nonzero entry rules out equality with any \(W(b^t)\), since
these powers preserve the last column in the exchanged frame.

[`rewrite_source`](../Proofs/CompassModesTranslate.lean) moves the
translation generator to the right in a free group on `Option α`.
The remaining letters are conjugates indexed by \(\mathbb Z\times\alpha\).
Under the map in [`periodic_injective`](../Proofs/CompassModesPeriod.lean)
these have levels \(mj+r(d)\). The off-axis conclusion forces this
word of conjugates to be trivial. A diagonal entry then determines the
translation exponent. Taking \(r=0,2\) proves the triple theorem.

The [two-ended comparison](fold-compass-offsets.md) allows two
independent paths and gives a separate scan covering straight jumps
through \(0,2,4\) and successive adjacent levels under explicit
exponent conditions. Arbitrary small powers and the full pair
\(W(a),W(b)\) remain outside these results.

## Verification

Each `CompassModes*.lean` module was checked individually with the
pinned Lean toolchain and replayed individually by `leanchecker`.
`#print axioms` on `Clusters.injective`, `periodic_injective`,
`triple` and `free_three` reported only `propext`, `Classical.choice`
and `Quot.sound`. No Comparator solution is claimed.
