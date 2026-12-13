# A quadratic bound from the symmetry of a complementary word

Import `Proofs.CompassSeven`. The results below are Lean proofs in
`Burau4.Compass`. Use the [binary encoding](fold-compass.md), with
\(p=\#P,\ q=\#Q,\ N=p+q,\ h=(N+p)/3\) for a closed word.
Write `Square` for a nonempty closed word satisfying
\(B^2=X^{2h}I\).

For every square word, with \(m=\min(p,q)\),
[`Square.short_minority`](../Proofs/CompassSpread.lean) gives
\[
                         N\le m(m-1).
\]
Combining this with the block argument gives a sharper result for
the odd square roots relevant to faithfulness,
\[
                m\ge7,\qquad 25\le N\le m(m-1)-6.
\]
The bound is uniform over all run lengths. The number \(m\) remains
unbounded.

## Recover a deleted run

Rotate a square word to \(P^n r\). The complement \(r\) may be any
word, including one starting or ending with P. Use the
[rank-one operator](fold-compass-gaps.md) \(U=vw\), with
\(v=(1,-X,X)^t\), \(w=(1,1,X)\), and let \(L(r)=w B_r v\).
The central identity is
\[
                       L(r)(X)=X^{2h+2}L(r)(X^{-1}).
\]
Here \(h\) refers to the original word, even when \(n>0\).

* The [seam matrix](../Proofs/CompassSeam.lean) \(H\) satisfies
  \(H^2=X^2 I\), \(B_r H B_{\mathrm{back}(r)}=X^{|r|}H\),
  and \(H U H=-X^2J\), where \(Q^3=I+(1+X)J\). Here `back`
  reverses and interchanges letters. Set
  \(O(r)=\operatorname{tr}(-J B_{\mathrm{back}(r)})\).
  [`Square.link_identity`](../Proofs/CompassSeamProjection.lean)
  and \(L(Pr)=-L(r),\ O(Pr)=-XO(r)\) yield
  [`Square.deleted`](../Proofs/CompassGapValue.lean),
  \(X^{|r|}L(r)=X^{2h} O(r)\).
* For a polynomial of degree at most \(k\), write \(R_k f=X^k f(X^{-1})\).
  An explicit [polynomial matrix](../Proofs/CompassReciprocal.lean) \(F\)
  of nonzero determinant satisfies
  \(F R_1 P=Q^tF,\ F R_1 Q=P^t F,\ F R_2 U=(-J)^tF\)
  entrywise. Multiplying along the word and comparing traces gives
  [`opposite_eq`](../Proofs/CompassSymmetry.lean),
  \(O(r)=R_{|r|+2}L(r)\).
* Combining the identities proves [`Square.reciprocal`](../Proofs/CompassCenter.lean)
  and the sum of the lowest and highest degrees of \(L(r)\) is
  \(2h+2\). Thus the degree extremes alone determine \(n\).
  For odd length, [`Square.p_gap`](../Proofs/CompassCyclicGap.lean)
  also forces \(n\le\operatorname{ord}_X L(r)\). This inequality
  is [strict](../Proofs/CompassFinite.lean) when \(p>q\).

## A four-integer calculation

At \(X=1\) the row \(w\) is a common left eigenvector of both steps
with eigenvalue \(-1\), so \(L(r)(1)=(-1)^{|r|}\). The symmetry gives
the [first moment](../Proofs/CompassMoment.lean)
\[
     M(r)=(-1)^{|r|} L(r)'(1)=h+1,\qquad
     2n+|r|+\#P(r)+3=3M(r).
\]
Any proposed context has at most one possible run length, even before
fixing its residue. A negative or nonintegral answer rules it out.

The executable [`scanMoment`](../Proofs/CompassScan.lean) reads \(r\)
from **right to left** starting at \((1,-1,1,1)\). The first three
coordinates are \((-1)^{|r|}B_r(1)v(1)\). Each row gives the update
on prepending one letter.

| Letter | New state from \((a,b,c,M)\) |
|---|---|
| P | \((2-c,-a,-b,M)\) |
| Q | \((2-b,-c,-a,M-c)\) |

Indeed \(L(Pr)=-L(r)\) and \(L(Qr)=-L(r)+(X-1)(B_r v)_2\).
Thus the calculation uses a fixed number of integers and no polynomial
expansion. The resulting equation is `Square.scan_gap`. As the P step
leaves the moment invariant, different cuts of the same P run give
the same restriction.

## The length bound and the correction term

The P step permutes and negates coordinates about \((1,-1,1)\).
The Q step does so with translation \((2,0,-2)\). Thus each coordinate
deviation has magnitude at most \(2q\), giving the preliminary
[bound](../Proofs/CompassQuadratic.lean) \(M\le(q-1)^2\).

For the sharper estimate track the counts of translations which
skipped each coordinate. Initialize \((x,y,z)=(0,0,0)\), and read
right to left using
\[
 P:(x,y,z)\mapsto(z,x,y),\qquad Q:(x,y,z)\mapsto(y,z+1,x).
\]
Their sum is \(q\). Put \(D=(x-y)^2+(y-z)^2+(z-x)^2\).
The third coordinate satisfies
\(c\ge1-2(q-z)\), with equality modulo four.
The expression
\[
                     3-3q+2q^2-3M-D
\]
starts at zero, stays unchanged under P and increases under Q by
\(3(c-1+2(q-z))\), a nonnegative multiple of twelve. See
[`moment_spread`](../Proofs/CompassSpread.lean) and
[`deficit_q` and `deficit_dvd`](../Proofs/CompassCongruence.lean).

Let \(A,B,C\) be the visit counts to the three reflection colors in
cyclic order starting at the initial color. [`loads_closed`](../Proofs/CompassVisits.lean)
gives \(A+x=B+y=C+z\) for a closed word. Hence
\(D=(A-B)^2+(B-C)^2+(C-A)^2\). For a square word the moment
formula with \(n=0\) now gives [`Square.visits_exact`](../Proofs/CompassCongruence.lean),
\[
                  2N+2q+D+12k=2q^2,\qquad k\in\mathbb N.
\]
Flipping letters if necessary yields the bound in terms of \(m\).

## Counting the correction without matrices

[`Square.pair_identity`](../Proofs/CompassPairs.lean) identifies
\(k\) exactly. Count each pair of Q positions, in word order, for
which the intervening word \(s\) satisfies
\[
                  \#P(s)-\#Q(s)\equiv 2\text{ or }3\pmod 6.
\]
The two Q's need not be consecutive. For example, in \(QQP^4Q\)
the outer pair contributes one and neither inner pair contributes.

The proof uses six counters \(h_j\) for Q's whose preceding prefix
has signed length \(j\bmod 6\). Prepending a letter shifts all six
counters and prepending Q also adds one to \(h_0\). By induction,
\[
  c=1+2(h_2+h_3-h_0-h_5),\qquad z=h_1+h_4.
\]
Thus the increment \(3(c-1+2(q-z))\) on prepending Q is exactly
\(12(h_2+h_3)\), as encoded by `badPairs`. These counters and
the four-integer moment are two ways to evaluate the same obstruction.

## The six-letter minority case is impossible

Orient the word so \(q=m\). The [block obstruction](fold-compass-runs.md)
forces a cyclic occurrence \(QP^nQ\) with \(n\equiv2\bmod3\)
when \(q\ge2\). Indeed, flip the steps and decompose at the P's.
If no block has type 2, the entire doubled block list is safe, which
contradicts `unsafe_double`. Rotate the chosen run to the start.
See [`Square.required_p`](../Proofs/CompassRequired.lean).

Write the resulting word as \(QP^nQ r\). Use \(h_i\) for the counters
of \(r\) alone. There are two possibilities.

* If \(n\equiv2\bmod6\), the displayed Q's already contribute one
  pair. Thus \(k\ge1\) and \(N+q+6\le q^2\).
* If \(n\equiv5\bmod6\), the increment over the count in \(r\) is
  \(h_2+h_3+h_4+h_5\). The skipped-translation count \(x\) of the
  entire word equals \(h_2+h_5\), so \(x\le k\).
  Since \(q=x+y+z\), one has
  \[
   2(D+12x+8-4q)=(y+z-2x-4)^2+3(y-z)^2.
  \]
  The pair identity now gives \(N+3q\le q^2+4\).

For \(q\ge5\) both cases give \(N+q+6\le q^2\). See
[`Square.improved`](../Proofs/CompassGapPairs.lean).
The three visit counts are at least eight and length is odd, so
\(N\ge25\). The original quadratic estimate gives \(m\ge6\) and the
new one excludes \(m=6\). If \(m=7\), closure and parity leave only
lengths 29 and 35. These are necessary conditions from
[`Square.seven_minority` and `Square.seven_lengths`](../Proofs/CompassSeven.lean).
No enumeration is needed. The later
[odd-gap count](fold-compass-swaps.md) excludes \(m=7\) entirely.

## What remains

[`faithful_iff_strata`](../Proofs/CompassStrata.lean) is the equivalence
\[
 \mathrm{Faithful}\quad\Longleftrightarrow\quad
 \forall m,\ \forall s\in\mathrm{stratum}(m),\
              \operatorname{tr} B_s\ne X^{h(s)}.
\]
On odd closed words [`trace_iff`](../Proofs/CompassTrace.lean)
identifies trace equality with the square relation. Flip letters to
make Q the minority. Each stratum is finite and includes the
[earlier tests](fold-compass-runs.md) and the complementary-word
and separation conditions for every rotation in both directions.
These conditions are necessary. Their sufficiency is not assumed.

[`faithful_iff_seven`](../Proofs/CompassSeven.lean) adds the two
sharper bounds to this equivalence. The [two-run reduction](fold-compass-slots.md)
allows further restrictions on a shortest witness. The remaining
problem is to rule out trace equality uniformly in \(m\), or to
exhibit a word attaining it under the stated conditions.

## Checks

The modules were checked individually with Lean 4.36.0. Focused
`leanchecker -v` replays passed for `CompassStrata`,
`CompassPairs`, `CompassCongruence`, `CompassScan`, `CompassSpread`,
`CompassCenter`, `CompassSeparated` and `CompassMinority`. The axiom audits of the
main reductions, bounds and gap tests returned only `propext`,
`Classical.choice` and `Quot.sound`. Neither alternative in
`Challenge.lean` is proved by this reduction.
