# Sixth-root lines and independent long runs

Import [`Proofs.CompassCuspCriteria`](../Proofs/CompassCuspCriteria.lean)
and open `Burau4.Compass.Cusp`. Use the [binary matrices](fold-compass.md)
\(P,Q\), with \(B_w\) their product in word order.

## Main results

Mark any disjoint nonempty constant blocks of lengths \(3m_i\) in
a word. Call these the slots. Write \(b\) for the number of unmarked
letters, \(r\) for the number of slots and \(W=b+2r\). There is no
maximality requirement on a block.

* If the slot lengths exceed \(W\) and neighboring slots have
  distinct transported lines at a primitive sixth root, **all nine
  entries of \(B_w\) are nonzero**. If the lines remain distinct
  across the join in the doubled template, an odd square is impossible.
* For a [minimal P-line return](fold-compass-returns.md) the pattern
  of any nonempty selection with all lengths at least \(W+3\) must
  contain **P before Q and Q before P**. This applies even when the
  lines coincide. Every such selection has at least three slots.
* In particular, take **any two disjoint constant blocks**, of lengths
  \(a,b'\) with arbitrary residues. If \(n\) letters lie outside those
  blocks, [`pair_limit`](../Proofs/CompassCuspPair.lean) gives
  \[
       \min(a,b')\le n+12,\qquad a+b'\le 3n+32.
  \]
  Here and throughout, `MinimalLine` means a return containing Q
  with no shorter such return weakly decreasing both letter counts.

The [three-block extension](fold-compass-matching.md) proves that a
nonempty selection with all lengths at least \(W+21\) must have
at least four slots. It also classifies families obtained by
increasing three alternating blocks together.

For example, consider the connector \(Q^5P\) between P and Q slots.
In the [four-line test](fold-compass-rays.md) the slots with equal
multiplicities cancel. In the [nine-state test](fold-compass-nine.md)
the connector sends the Q line, state 8, to the P line, state 0.
The sixth-root lines are distinct. [`sample_full`](../Proofs/CompassCuspExample.lean)
proves that every entry for
\[
             u\,P^{3a}Q^5P Q^{3b'}v
\]
is nonzero when \(3a,3b'>|u|+10+|v|\). The two exponents can
vary independently. This example compares the line labels only.

## An infinite set of lines with a degree formula

Take \(D=1-X+X^2\) and \(E=\mathbb Z[s]/(D(s))\), with
\(\bar s=1-s\). The norm of \(a+bs\) is \(a^2+ab+b^2\).
Use the [invariant matrix](../Proofs/CompassCuspForm.lean)
\[
 G=\begin{pmatrix}
 2s&1+s&s(1+s)\\s(1+s)&2s&s(1+s)\\1+s&1+s&2s
 \end{pmatrix},
 \qquad v^*=\bar v^tG,\qquad N(v)=vv^* .
\]
The seed columns are \(v_P=(1,-s,s)^t\), \(v_Q=(s,1,-1)^t\).
Their dual rows are \((1,1,s)\), \((s,1,s)\). The transported
columns \(B_u(s)v_d\) are primitive and isotropic, so \(N(v)^2=0\).
Use \(N(v)\) as the label of a transported line.

Two facts make this useful.

1. Distinct labels force \(v^*w\ne0\). Pull back by the inverse steps
   of the first column. Any vector orthogonal to a seed decomposes
   into a multiple of that seed plus a multiple of \((0,-s,1)^t\).
   Isotropy forces the latter coefficient to vanish. Primitivity
   makes the first coefficient a unit, of norm one.
   See [`collinear`](../Proofs/CompassCuspNull.lean) and
   [`Orbit.pair`](../Proofs/CompassCuspOrbit.lean).
2. Every coordinate of an orbit column and its dual is nonzero.
   Reducing \(s\) to \(-1\) modulo three gives signed permutations.
   This [argument](../Proofs/CompassCuspLive.lean) also works after
   multiplying the row on the right by any fixed word.

First let all slots grow with a common parameter \(k\), using
\(6km_i\) letters per slot. In Lean this is `Ray.word k l`.
With \(\epsilon_P=1,\epsilon_Q=-1\), [`scalar_step`](../Proofs/CompassCuspOrbit.lean)
gives
\[
 B_d(s)^{6km}=I+2(1+s)km\epsilon_d N(v_d).
\]
Move the fixed steps to the right. Each slot now has a label
\(N(B_u(s)v_d)\), where \(u\) is the **fixed part** of its strict
prefix, and a signed multiplicity \(\epsilon_d m\).
[Combine adjacent equal labels](../Proofs/CompassCuspCancel.lean)
by adding multiplicities, deleting zeros. Let \(j\) be the remaining
number of labels. Already \(N(P(s)^{6k}v_Q)\) are
[pairwise distinct](../Proofs/CompassCuspInfinite.lean) as \(k\) varies.

If \(j=0\), the entire specialized matrix is constant in \(k\).
Otherwise **every entry has degree exactly \(j\) in \(k\)**.
Its top coefficient comes from the ordered product of all remaining
nilpotents, times the fixed matrix and a nonzero scalar. The internal
pairings are nonzero by fact 1 and the endpoints by fact 2.
See [`top_ne`](../Proofs/CompassCuspLeading.lean),
[`exact_degree`](../Proofs/CompassCuspDegree.lean) and
[`test_eval` and `test_degree`](../Proofs/CompassCuspTest.lean).

Consequently, a given entry can vanish as an integral polynomial
for at most \(j\) values of \(k\) if \(j>0\). Every such value
satisfies \(6k\le W\) by the earlier [sampling bound](fold-compass-rays.md).
For squares test the doubled template, using an off-diagonal entry.
If its reduced list is nonempty, \(3k\le W\).

## Independent lengths

Now `expand l` uses \(3m_i\) copies per slot. Keep each fixed step.
For each P slot substitute \(U=v_P(X)(1,1,X)\), and for each Q slot
substitute \(V=DI-R\), where \(R=v_Q(X)(X,1,X)\) and the columns
are the seed formulas with \(X\) in place of \(s\).
Write \(C\) for the resulting matrix, `clip l`. The triple-power
formulas prove the [congruence](../Proofs/CompassCuspCut.lean)
\[
  c B_w\equiv C\pmod{X^t},\qquad (c,X)=1,\qquad
  t\le 3m_i\text{ for every slot}.
\]
Each entry of \(C\) has degree at most \(W\). At \(s\), \(U\)
becomes \(N(v_P)\) and \(V\) becomes \(-N(v_Q)\).
Thus the [coefficient of the product of all slot terms](../Proofs/CompassCuspClip.lean)
is a scalar multiple of \(C(s)\).

`apart l` means there is at least one slot, multiplicities are
nonzero, and consecutive labels are distinct **before** combining.
It gives \(C(s)_{ij}\ne0\) for all \(i,j\). Take \(t=W+1\)
in the congruence to get [`independent`](../Proofs/CompassCuspBound.lean).

For an odd square, adjoining a second copy with `apart (l++l)`
forces \(C(s)^2\ne0\). The rank-one identity
\(C(s)^2=\operatorname{tr}(C(s)) C(s)\) then forces a nonzero
clipped trace. Since the trace of an odd square is \(X^{h(w)}\),
we obtain \(h(w)\le W\). The length bound
\(|w|\ge b+r(W+1)\), closure and the previous minority bound
force \(r=1\). That last block exceeds the cyclic gap bound.
See [`few_slots`](../Proofs/CompassCuspTrace.lean) and
[`no_odd_square`](../Proofs/CompassCuspLong.lean).

The congruence also computes the [gap orders](fold-compass-gaps.md).
Put \(U\) or \(I\) on either side of \(C\). If its new corner is
nonzero of order \(e<t\), [`stable.exact`](../Proofs/CompassCuspOrder.lean)
gives the same order with \(B_w\). For two \(U\) endpoints the
order is at most \(W+2\) by the trace identity. Distinct neighboring
labels after padding with P slots suffice for nonvanishing.
[`Chain`](../Proofs/CompassCuspChain.lean) composes arbitrarily
many such pieces using only local comparisons. A separating P run
longer than the sum of the adjacent orders suffices at each join to
rule out a square on a cycle.

## Why a minimal return needs both changes of direction

Suppose \(B_w\) carries the \(d\) line to P. Then
\(U B_w=B_w U_d\) where \(U_P=U,\ U_Q=R\).
Choosing \(t=W+3\) in the congruence yields
[`clip_intertwine`](../Proofs/CompassCuspTransport.lean),
\(UC=CU_d\), exactly, by the degree bound \(W+2\).
At \(s\) the matrix \(C(s)\) has rank at most one if there is
a slot. Since \(U(s)^2=0\), \(U(s)C(s)=C(s)U_d(s)=0\).
Indeed the two sides have equal entries and the product of
corresponding entries equals \((U C U_d)_{ij}C_{ij}\) at \(s\).
Hence both the left P extension and the right \(d\) extension
[have a collision](../Proofs/CompassCuspReturn.lean).

For a minimal P return one can do more over the original polynomials.
[`killed`](../Proofs/CompassCuspFirst.lean) proves \(C v_P(X)=0\).
Otherwise this column lies on the P line. If the first slot is P,
the preceding fixed word must itself return. Commuting its projector
through would let us remove the P block, contradicting run uniqueness.
If the first slot is Q, the column lies in the image of the Q plane
by the preceding fixed word. This plane contains neither seed line.
Indeed the defining row on the pulled-back seed gives a sum of three
signs at \(-1\) after clearing the inverse by the adjugate.
See [`miss_line`](../Proofs/CompassCuspPull.lean).

Assume all selected Q's precede all selected P's. Apply \(C\) to
\(v_P(X)\) from right to left. P projections preserve nonvanishing
by the [nonzero link](fold-compass-gaps.md). The Q projections
also preserve it, for three reasons.

* At the right boundary, killing the column would let us drop that run.
* With another Q slot immediately to the right in the selected order,
  its transported plane cannot meet the Q line by `miss_line`.
* With a P slot next, killing the column means that the intervening
  fixed word \(u\) carries P to Q. The invariant form then gives
  \(R B_u=B_u U\). Now \(Q^3 B_u P^3=X^3 B_u\), so we can
  [erase three letters on each side](../Proofs/CompassCuspErase.lean).
  The length assumption leaves at least one Q, contradicting minimality.

This [contradiction](../Proofs/CompassCuspOrdered.lean) forces P before Q.
A symmetric form for which both steps and \(U\) are self-adjoint
gives [`link_reverse`](../Proofs/CompassCuspReverse.lean).
Reversal preserves minimality, forcing Q before P too.
See [`turns` and `three`](../Proofs/CompassCuspAlternation.lean).
For arbitrary block lengths keep each remainder modulo three fixed.
With one block the resulting bound is its exterior length plus eight.
With two, the smaller length is at most the exterior length plus twelve.
Apply the one-block bound to the larger to get the stated sum bound.

## Verification and scope

[`faithful_iff_open`, `faithful_iff_closed` and `faithful_iff_minimal`](../Proofs/CompassCuspCriteria.lean)
incorporate the tests into the corner, odd-square and minimal-return
reductions. They still quantify over unbounded families. In particular
there need not be a nonempty selection satisfying the length threshold,
and the argument does not rule out a zero clipped column for an
alternating selection.

The modules passed individual Lean 4.36.0 checks and focused
`leanchecker -v` replays. The axiom audits of the three criteria,
`pair_limit`, `count_entries`, `independent` and `no_odd_square`
reported only `propext`, `Classical.choice` and `Quot.sound`.
Neither challenge alternative has been discharged.
