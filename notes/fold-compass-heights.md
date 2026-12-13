# Cutting the binary walk into pairs and triples

**Lean-verified reduction.** Import `Proofs.CompassHeightsTests` and open
`Burau4.Compass.Heights`. The main result is
[`faithful_iff_tests`](../Proofs/CompassHeightsTests.lean).
It leaves two unbounded questions. There is no claim of a solution
to either challenge target.

* Do the two matrices \(b,a^{-1}\) in the normalized folding representation
  generate a free positive monoid? Here \(a,b\) correspond to the free
  generators `false,true`, respectively. Their positive products are
  [`positive`](../Proofs/CompassHeightsPositive.lean).
* Can a word in \(PQ,QP,PPP,QQQ\) satisfying the conditions below, with
  at least **two** \(QQQ\) pieces, have trace \(3X^q\)?
  Here \(q\) counts all the Q letters after expanding the pieces.

Faithfulness is equivalent to a yes to the first question and a no to
the second. The first question is exactly the case of **one** \(QQQ\)
piece. [`faithful_iff_shape`](../Proofs/CompassHeightsCriterion.lean)
keeps the cases together if one wants to work only with polynomial traces.
Both formulations use the same [binary matrices](fold-compass.md).

## Minimizing the height range

The [equal-count theorem](fold-compass-exchange.md) supplies a nonempty
word with \(p=q\) and \(B_w=X^q I\) under failure of faithfulness.
Call this an identity. Let P increase height by one and Q decrease it
by one. Include both endpoints. Rotate the word to start at a minimum,
so all heights lie in \([0,n]\). First minimize \(n\) over all identities.

Every Q descends from a height in \([1,n]\). The six direction counts
\(H_i\) in the [return test](fold-compass-returns.md) count these
heights modulo six. They satisfy
\[
  H_0-H_3=H_2-H_5=H_4-H_1 .
\]
If \(n\le4\), then \(H_0=H_5=0\), forcing \(H_2=H_3=0\).
A descent from 4 would require a later descent from 2 to return
to 0, so \(H_4=0\). This forces \(H_1=0\), which is impossible.
[`at_least_five`](../Proofs/CompassHeightsProfile.lean) works
without minimality.

Now take the [pivot](fold-compass-pivot.md) at residue 0 modulo three.
Start just after the first P. At nonpivot endpoints the change sends
a level \(k\equiv1\) to \(k-1\) and a level \(k\equiv2\) to \(k\).
The internal levels of the replacement pieces also stay in \([0,n]\).
The resulting walk starts at 0. If \(n\not\equiv2\), we have the following
strict decrease.

* For \(n\equiv0\), no visit to \(n\) survives.
* For \(n\equiv1\), a visit can survive only by replacing QP from
  \(n\) by PQ from \(n-1\). This accounts for at most one visit
  per old visit. The last departure from \(n\) cannot be such a pair
  because the old walk ends at 1.

[`fewer`](../Proofs/CompassHeightsVisits.lean) counts visits before
steps. Minimizing this count among walks of minimum width gives a
contradiction in both cases. Thus [`Least.residue`](../Proofs/CompassHeightsResidue.lean)
gives \(n=3m+2,\ m\ge1\). The walk occupies \(3(m+1)\) levels.
This argument can increase word length.

## Crossing between triples of levels

Group levels \(3j,3j+1,3j+2\) together. Among identities of minimum
width, minimize the number of traversals of edges \(3j+2\leftrightarrow3j+3\).
[`Tight`](../Proofs/CompassHeightsTight.lean) expresses these two minima.
The pivot above preserves the strip and decreases this count by
**twice** the number of PQ backtracks starting at residue 2
([`saved`](../Proofs/CompassHeightsCrossings.lean)). Reflection of
the strip exchanges P and Q and preserves crossings. Thus neither
kind of immediate return across such an edge is possible.

Start at height 1. A visit to a central level \(3j+1\) is followed
by another such visit in exactly one of four ways.

| Piece | Expanded word | Change in \(j\) |
|---|---|---|
| A | PQ | 0 |
| B | QP | 0 |
| C | PPP | 1 |
| D | QQQ | −1 |

[`failure_packed`](../Proofs/CompassHeightsPacking.lean) proves that a
failure gives an identity of this form. Erase A and B and read C,D as
up and down. This is `spine s`. It starts at 0, stays in \([0,m]\),
visits \(m\) and ends at 0. Write \(r\) for the number of D pieces.
Then \(1\le m\le r\), and there are also \(r\) C pieces.

There is a stronger cyclic restriction. Between a C and the next D,
when there are only loops between them, there must be an A.
Between a D and the next C there must be a B. For example, the
forbidden pattern \(C B^j D\) contains
\(PP(QP)^j QQ\) starting at residue 2. A pivot gives
\(P(PQ)^j Q\). For \(j=0\) this is a forbidden immediate return.
For \(j>0\) this has the original form with \(j-1\). Crossing
minimality is preserved at each step. See
[`Tight.no_reversal`](../Proofs/CompassHeightsReversals.lean) and
[`Far`](../Proofs/CompassHeightsSpine.lean).

## Counting loops

The following [integer calculation](../Proofs/CompassHeightsArea.lean)
must return the origin. Start at \((0,0,0)\), and apply the pieces
from **right to left**.

| Piece | New point |
|---|---|
| A | \((x+1,y,z+y-1)\) |
| B | \((x,y+1,z-x-1)\) |
| C | \((-x,-y,z)\) |
| D | \((-x-2,2-y,z+2(x+y))\) |

Indeed the coordinates of the older `scanMoment` are
\((1+2x+2y,-1-2x,1-2y,1+q+2z)\), with \(q\) taken on the suffix
processed so far. The link of an identity is \(X^q(1-X+X^2)\),
so the required moment is \(1+q\).

Let \(a_0,b_0\) count the A and B pieces. Give each piece the sign
\((-1)^i\) where \(i\) counts crossings strictly before it, and
let \(t\) be the signed count of D. The signed counts of A and B
are \(2t,-2t\). Hence \(a_0,b_0\) are even. Each is positive since
only an A can reach the top and only a B can reach the bottom.
The two noncentral reflection colors have counts \(2r+a_0,2r+b_0\),
each [at least fourteen](fold-turn-mass.md). Thus
[`Tight.limits`](../Proofs/CompassHeightsEdges.lean) gives
\[
 q=3r+a_0+b_0,\qquad q\ge\max(3r+4,28-r)\ge22,\qquad q\equiv r\pmod2 .
\]
If \(m=1\) the crossings alternate, so \(t=-r\). Now \(a_0,b_0\ge2r\)
and [`Shape.width_five`](../Proofs/CompassHeightsParity.lean) gives
\(q\ge\max(7r,28-r)\ge25\). These bounds apply to the stated
representatives. The proof does not transfer their length bounds to
an arbitrary original braid.

## One excursion and the positive monoid

For \(r=1\) rotate to \(C u D v\), with \(u,v\) words on A,B.
In the [reflection model](fold-reflection-normal-form.md), use
\(S,T,U\) in cyclic order and write \(A=ST=b,\ B=SU=a^{-1}\)
for the normalized pair products. The corresponding products for
the triples are \(C=AB^{-1}S,\ D=BA^{-1}S\). Since conjugation by
\(S\) inverts each of A,B, [`excursion_iff`](../Proofs/CompassHeightsCollision.lean)
gives
\[
 B_{C u D v}=X^q I \quad\Longleftrightarrow\quad
 A v A=B\,\operatorname{reverse}(u)\,B
\]
where the left side uses expanded polynomial words and the right
side uses normalized products. Every positive collision gives a
collision in this form. A nonempty positive product cannot be 1
by the width-two strip. Strip common ends from a shortest collision.
The remaining first letters differ and the last letters differ.
Concatenate the two sides with equal products chosen from the same
two words to arrange matching first and last letters on each side.
See [`free_iff_excursions`](../Proofs/CompassHeightsMonoid.lean) and
[`free_iff_two`](../Proofs/CompassHeightsTwo.lean).

The [counts](../Proofs/CompassHeightsCounts.lean) satisfy
\[
  |u|_A=|v|_A+2,\quad |v|_B=|u|_B+2,\quad |u|_A,|v|_B\ge7 .
\]
Thus \(|u|=|v|\ge12\) and \(q=2|u|+3\ge27\) is odd.
These conditions define the domain of `CollisionTest`. A violation
of that test or of the remaining trace condition gives an explicit
nontrivial kernel braid via `collision_decode` or `shape_decode`.

The [seven-turn argument](fold-compass-seven.md) raises the
single-excursion bound to \(q\ge31\). It also rewrites the positive
monoid question as injectivity of products of singleton turns
with arbitrary integer indices.

## Verification

The 20 `CompassHeights` modules passed individual Lean checks and
individual `leanchecker` replays. The axiom audits of `faithful_iff_tests`,
`Tight.candidate`, `free_iff_test`, `Shape.width_five`, `Tight.limits`
and the two decoders reported only `propext`, `Classical.choice` and
`Quot.sound`. No bounded word search or full Comparator run was used.
