# Reconstructing complete powers from both Laurent ends

**Lean-verified partial results.** Import
[`Proofs.CompassOffsetsObstruction`](../Proofs/CompassOffsetsObstruction.lean).
The namespaces `Resolve` and `Offsets` extend
`Burau4.Compass.Signal.Band.Spectrum.Incidence`. Use the
[folding generators](fold-to-free-group.md) \(a,b\), put
\(W=\rho\circ\mathrm{foldFree}\), and write \(G_i(k)=b^{-i}a^k b^i\).
For a list \(w\) of pairs \((i,k)\), `spell w` is the product of those
powers in written order.

## Results

* [`Offsets.unique`](../Proofs/CompassOffsetsRead.lean) proves that
  \(W(\mathrm{spell}(v)b^m)=W(\mathrm{spell}(w)b^n)\) forces \(v=w\)
  and \(m=n\) if both lists pass the integer test below. A single column
  after exchanging generators already determines the list (`Offsets.read`).
  This comparison permits different sets of levels and arbitrary signs.
* [`Offsets.one_power`](../Proofs/CompassOffsetsObstruction.lean) also
  allows an extra \(G_i(k)\) on the left of the first word, with **any**
  exponent, provided neither list begins at level \(i\). Equality then
  forces \(k=0\). Thus no conjugate of any Nielsen transform of a
  nontrivial kernel word can have the form
  \[
       G_i(k)\,\mathrm{spell}(v)\,b^m\,\mathrm{spell}(w)^{-1}
  \]
  under these hypotheses (`Offsets.obstruction`).
* [`Resolve.end_unique` and `bridge`](../Proofs/CompassResolveCut.lean)
  also compare two independent [paths with returns at distance two](fold-compass-modes.md).
  The paths may have unrelated divisors. No return rule is needed across
  their join. `Resolve.Parsed.decode` and `Offsets.parsed_of_pass`
  permit comparing one path from each method.

## Four integers and an exact threshold

Read from right to left. At each Laurent end use the oriented column
\(v=(x,y,c)\) of the [eigenform calculation](fold-compass-modes.md).
At the second end the column is \(v^*=(\bar x,\bar y,z\bar c)\), with
\(\bar z=z^{-1}\). Put \(p=\deg P,\ f=\deg F,\ m=\deg M\) at the current
end. The profile consists of the two differences
\[
           r=p-f,\qquad d=f-m .
\]
Require \(r\ge3,\ d\ge1\) at **both** ends. The empty list passes.
For the rightmost power of magnitude \(n\), start each profile at
\((n+1,n)\), requiring \(n\ge2\).

For a new power \(G_i(k)\) on the left of \(G_j(l)\) require \(i\ne j\)
and \(k\ne0\). Put \(n=|k|\), and take the displacement
\(u=\mathrm{sign}(k)(i-j)\) above, negating it below. Apply the row
for each end and **add \(n\) to both entries** of the resulting pair.

| Displacement | Signs of \(k,l\) agree | Signs differ |
| --- | --- | --- |
| \(u\le-3\) | \((0,0)\) | \((0,0)\) |
| \(-2\) | \((0,0)\) | \((2-r,0)\) |
| \(-1\) | \((1-r-d,0)\) | \((r-1,0)\) |
| \(1\) | \((1,2-r)\) | \((1,r+d)\) |
| \(2\) | \((1,r-1)\) | \((1,1)\) |
| \(u\ge3\) | \((1,1)\) | \((1,1)\) |

[`Correct.more`](../Proofs/CompassOffsetsUpdate.lean) proves these
are exact differences from the Laurent column as long as the input
profiles pass. The update remains exact at the first rejection.

Only the old profile at the **negative** displacement is needed to
test whether \(n\) is large enough. The minimum accepted \(n\) is

| Distance | Equal signs | Opposite signs |
| --- | --- | --- |
| 1 | \(2+r+d\) | 2 |
| 2 | 3 | \(1+r\) |
| At least 3 | 3 | 3 |

[`more_iff`](../Proofs/CompassOffsetsExtend.lean) proves necessity
and sufficiency for this scan. The table uses the inequality
\(r_{\rm positive}\le r_{\rm negative}+d_{\rm negative}\) below.
In particular any passing suffix can be extended at any other level
by all sufficiently large powers of either sign.

[`rising_passes`](../Proofs/CompassOffsetsStairs.lean) accepts
\(G_{N-1}(b_0+(N-1)q)\cdots G_1(b_0+q)G_0(b_0)\) for all \(N\ge1\),
\(b_0\ge2,\ q\ge b_0+3\). At the lower end \(d\) equals the last
magnitude and \(r\) alternates between \(b_0+1\) and \(q-b_0\).
`straight` accepts arbitrary sequences of levels with successive
distances at least two when all powers are a fixed \(k\ge3\).
Thus the levels \(0,2,4\) can be traversed without a return.

## How to compare the exponents

Call an end quiet if \(F\ne0\) and \(\deg M<\deg F\). The
[location test](../Proofs/CompassResolveLocate.lean) distinguishes
a signed level, even when only one end has the usual strict leading
pattern. Moving from one proposed level to another shifts the two
first entries in opposite directions and may swap them. At one of
the ends a shift of magnitude at least two makes the first entry
dominate, violating quietness. The strict leading pattern eliminates
the zero-shift swap and one of the unit shifts. For the remaining
adjacent switch, [`Quiet.switch`](../Proofs/CompassResolveUnit.lean)
shows \(M,F\) acquire the very same degree.

Once the level is known, cancel one of the two proposed powers. To
establish equality of their exponents it suffices to show that a
nonzero power at that level cannot connect the two remaining tails.
For distance at least two, even a unit power makes the column quiet
at both ends. At adjacent levels one end might fail this test.

The [norm identity](../Proofs/CompassResolveNorm.lean) handles the
latter case. With \(Z=z+z^{-1}\) and primes denoting the forms on
\(v^*\), it is
\[
        PM'+MP'-ZFF'=(2-Z)(-Z).
\]
Since \(F'=\bar F\), \(f+f'\ge0\). The profile inequalities give
\(p+m'\le f+p'\) by bounding the other terms. This is the comparison
used in the threshold table.

Before a power at an adjacent level, one end has \(\deg M=\deg F\)
and the other has \(\deg P=\deg F+1\). After any positive number of
oriented steps either both ends are quiet, or one end is quiet **and**
has \(\deg P\le\deg F\). In the delicate equal-sign case the first
outcome holds for \(n>p-f-2\). Otherwise the norm bound gives
\(n+1+m'\le p'\) at the opposite end, yielding the second outcome.
[`Balanced.after`](../Proofs/CompassResolveBoundary.lean) proves
this dichotomy. Neither outcome is compatible with another adjacent
input. [`Candidate.read`](../Proofs/CompassResolveAdjacent.lean)
then identifies the complete exponent in one comparison.

## Scope and checks

Each `CompassResolve` and `CompassOffsets` module was checked separately
by Lean and replayed with `leanchecker`. The main results use only
`propext`, `Classical.choice` and `Quot.sound` or a subset.
Failing the test does not imply a relation. For example even a singleton
power of magnitude one fails the profile inequalities. Neither challenge
target is settled.
