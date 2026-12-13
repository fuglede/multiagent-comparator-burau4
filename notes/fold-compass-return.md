# Coefficient constraints on a return to the empty column

**Lean-verified partial results.** Import
[`Proofs.CompassSpacingFamily`](../Proofs/CompassSpacingFamily.lean).
Namespaces `ReturnPath` and `Spacing` extend
`Burau4.Compass.Signal.Band.Spectrum.Incidence`.
See the [first coefficient obstruction](fold-compass-mismatch.md) for
the column convention and why a strict competitor yields descending steps.

## Reading the first two unmatched coefficients

Fix a Laurent end. Consider a reduced descending step \(p\) from \(qw\).
For its oriented input \((X,I,c)\), use the data
\[
 c=az^h+mz^{h-1}+\cdots,\quad E=I+c=tz^j+nz^{j-1}+\cdots,\quad
 F=z^kX+c=fz^{j+1}+\cdots.
\]
We assume \(a,t\ne0\) and a shift \(k\) with \(\deg F\le j+1\).
The coefficient \(f\) can be zero. Put \(D=h-j\), so \(D\ge2\).

Suppose the output after this step agrees with a strict word.
Its letters can be removed in sequence by prepending their inverses.
The copied input \(X\) is nonzero since \(j+1<h\), so there is always
a further step while the data hold. At \(D\ge4\), the observation
retains its first two coefficients and drops one degree. The
[next input errors](../Proofs/CompassReturnErrors.lean) satisfy
\[
 zx'+c'=-z^2 E,\qquad z^{k-1}y'+c'=(1+z)E+z^{-1}F.
\]
Here is the forced [update](../Proofs/CompassReturnDeep.lean), using
the sign of the new decreasing step relative to the preceding one.

| Choice | New \(D\) | New \(t\) | New \(n\) | New \(f\) |
| --- | --- | --- | --- | --- |
| Keep sign | \(D-2\) | \(t\) | \(n+t+f\) | \(-t\) |
| Change sign | \(D-3\) | \(-t\) | \(-n\) | \(0\) |

At depth [two](../Proofs/CompassReturnTwo.lean) or
[three](../Proofs/CompassReturnThree.lean) the next decrease requires
\(t=-a\). Write \(s\) for the sign choice at this boundary.

| Depth | Keep sign | Change sign |
| --- | --- | --- |
| 2 | \(m+n\in\{a,2a\}\) | \(m+n\in\{0,a\}\) |
| 3 | impossible | \(m+n\in\{a,2a\}\) |

At depth two the next possible leading coefficient of \(c'\) is
\(m+n-a\). At depth three it is the shifted active entry that
cancels, leaving \(a-m-n\) as its next possible coefficient.
[`Data.route`](../Proofs/CompassReturnRoute.lean) extracts these
choices as an actual prefix, through the boundary, of the competitor's
sign comparisons.

## Counting blocks, then using a third coefficient

Among the choices **before** the boundary, let \(L\) be their number,
\(U\) the number of sign changes, and \(B\) the number of nonempty
maximal blocks of keep-sign choices. Let \(f_0=f\) if the first
choice keeps the sign and zero otherwise. The
[coefficient equation](../Proofs/CompassReturnEquation.lean) reads
\[
 D_{\rm end}=D-2L-U,\qquad (-1)^U t=-a,\qquad
 m+(-1)^U(n+f_0)=(B+r)a ,
\]
where \(r\in\{0,1,2\}\) is the multiplier in the boundary table.
One keep-sign step contributes a correction, then the new value of
\(f\) cancels the correction at every further step of that block.

For \(a=t=1,\ f=0\) this implies
\(D\ge5\) and \(0\le 5(m-n)\le D+11\).
If \(m=n\) it forces \(B=r=0\), so all \(L\) choices change sign,
\(L\) is odd, and \(D=3L+2\equiv5\bmod 6\). The boundary choice
also changes sign ([`Route.equal`](../Proofs/CompassReturnBudget.lean)).
Moreover
\[
 [z^{j-2}]E=[z^{h-2}]c .
\]
Indeed each pre-boundary switch transports the third coefficient of
\(c\) unchanged and negates that of \(E\). At the boundary the new
observation has height \(h-2\) in the current coordinates. Switching
requires displacement \(-1\), and
\[
 z^{-1}x'+c'=z^{-1}c+zE-z^{-2}c'
\]
must have zero coefficient at \(h-3\).
[`Data.paired_third`](../Proofs/CompassReturnRigid.lean) proves the
corresponding signed statement for any nonzero \(a\).

These apply to the last peak of **every reduced nontrivial kernel
word**, separately at each end. Either the unused error has degree at
least \(j+2\), or the integer constraints and the signed third
coefficient test apply ([`kernel_test`](../Proofs/CompassReturnPeak.lean)).
They are necessary conditions. Passing them does not establish a kernel.

## Recovery from one remembered displacement

[`Spacing.accepts`](../Proofs/CompassSpacingScan.lean) reads from
right to left. At fixed end \(b\), the displacement on prepending
\(p\) to \(qw\) is \(k=(-1)^b\,\mathrm{sign}(p)(p_1-q_1)\).

* A sign change requires \(k=-1\) and leaves memory unchanged.
* The first same-sign step can have any displacement. Remember it.
* Each subsequent same-sign step must repeat the remembered integer
  or decrease it by at least two. Remember the new value.

A passing word is unit at this end and unique among **all** strict
words there. [`end_unique`](../Proofs/CompassSpacingDecode.lean)
also recovers the terminal power of the other generator from matrix
equality, and `no_cut` excludes the corresponding kernel cuts.

To prove this, write \(E=z^s y+c\) in a suffix frame, with \(s\)
one plus the remembered displacement once there is one. Initially
\(y=0\). The [invariant](../Proofs/CompassSpacingOrder.lean) keeps
\(a=t=1,\ f=0,\ m\le n\). At \(j<h\) and \(m=n\) it also gives
\([z^{j-2}]E<[z^{h-2}]c\). Each possibility for a competing
head contradicts [`agreement`](../Proofs/CompassReturnHead.lean).
The proof tracks two coefficients of \(x+c\) to propagate this
inequality at [repeats](../Proofs/CompassSpacingRepeat.lean),
[larger decreases](../Proofs/CompassSpacingSpace.lean) and
[sign changes](../Proofs/CompassSpacingTurn.lean).

At the upper end any string of positive letters at level \(i\) and
negative ones at \(i+1\) passes. Interchange the order of the levels
at the other end. As an example, two negatives at level 1 followed
in written order by \(N\ge5\) positives at level 0 have depth \(N\).
The earlier `Mismatch.check` rejects all of them. See
[`neighboring.unique` and `unbounded`](../Proofs/CompassSpacingFamily.lean).

All 15 `CompassReturn` modules and nine `CompassSpacing` modules
through `Family` passed individual Lean checks and `leanchecker`
replays. The audited theorems use only `propext`, `Classical.choice`
and `Quot.sound` or a subset. Neither challenge target is settled.
