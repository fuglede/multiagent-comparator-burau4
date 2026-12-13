# One polynomial per binary word

**Lean-verified reduction.** In `Burau4.Compass`, let \(P,Q\) denote
the two [step matrices](../Proofs/CompassSteps.lean) over \(\mathbb Z[X]\),

\[
P=\begin{pmatrix}-1-X&-1-X&-X\\X&0&0\\0&1&0\end{pmatrix},
\qquad
Q=\begin{pmatrix}-1-X&-1&-1-X\\0&0&X\\1&0&0\end{pmatrix}.
\]

Write \(B_w\) for their product in word order and \(f_w=(B_w)_{00}\),
using zero-based indices. In Lean, `pencil w` is \(B_w\), with `true`
for \(P\) and `false` for \(Q\).

[`faithful_iff_corner`](../Proofs/CompassCorner.lean) proves

\[
 \rho \text{ is injective}
 \quad\Longleftrightarrow\quad
 \forall w\in\{P,Q\}^*,\quad f_w\ne 0.
\]

There is no closure, length or primitivity condition on \(w\).
Zero means the zero polynomial. For example \(f_{PPPP}(1)=0\) does
not qualify. [`witness_spec`](../Proofs/CompassObstructions.lean)
constructs a nonidentity braid with identity Burau image from any
such polynomial zero. No zero is known here. The
[run calculations](fold-compass-runs.md) prove nonvanishing for
infinite families and restrict where to look for a zero.
The [long-run argument](fold-compass-gaps.md) bounds the length of
any corner zero at fixed minority count. For odd square roots the
[symmetry and moment argument](fold-compass-symmetry.md) gives
\(m\ge7\) and \(|w|\le m(m-1)-6\), where \(m=\min(\#P,\#Q)\).
The [two-run reduction](fold-compass-slots.md) constrains all pairs
of run lengths in a shortest counterexample.
The [cyclic pairing argument](fold-compass-swaps.md) raises the
minority bound to eight and forces at least ten cyclic runs. A
corner zero needs at least five linear runs. The
[simultaneous shortening theorem](fold-compass-pumping.md) bounds
all run lengths at fixed run count and produces a whole arithmetic
progression from a sufficiently long solution.
The [four-line test](fold-compass-rays.md) shows that the growing
runs of such a progression must cancel in a specific order. A
common-period argument also limits the total length removable
from a shortest word.
The [first-column norm](fold-compass-phases.md) forces two signed
powers with predicted exponents. Every corner zero now satisfies
\(m\ge4\) and \(|w|\le m^2+m\). The
[line-return criterion](fold-compass-line.md) gives a separate
equivalence and shows that two variable runs admit at most one
solution unless a whole family of redistributions works.
The [two scans for a line return](fold-compass-returns.md) and
[nine states at a cube root](fold-compass-nine.md) prove that a
P-line return containing Q needs at least eight Q's and nineteen
letters. The length of every run in a minimal return is determined by
the two surrounding words. For the square criterion, the nine states
give linear equations for all run lengths and a formula for the
lengths passing the first derivative test and moment equation.
An infinite family shows why these conditions alone cannot suffice.
The [sixth-root line test](fold-compass-cusp.md) uses infinitely many
lines and treats independently varying lengths. In a minimal P-line
return, any nonempty selection of blocks of lengths divisible by three
that each exceed the fixed length plus twice the number of selected
blocks plus two must include both P before Q and Q before P.
The [three-block argument](fold-compass-matching.md) bounds the
shortest of any three disjoint constant blocks by the number of
remaining letters plus 34. For three alternating blocks grown
together in steps of six, three distinct returns force all increments
to work and identify which fixed words transport the seed lines.
The [pivot move](fold-compass-pivot.md) changes the length of a
binary word while preserving normalized line and corner tests.
The [two-line and trace argument](fold-compass-exchange.md) reduces
faithfulness to excluding \(\operatorname{tr} B_w=3X^n\) for cycles
with exactly \(n\) letters of each kind, \(n\ge21\). One can restrict
to words that resist shortening at every cyclic cut.
The [height argument](fold-compass-heights.md) instead minimizes
the range of the walk with P up and Q down, then the number of
crossings between triples of levels. This gives a criterion using
only the pieces \(PQ,QP,PPP,QQQ\). The case of one triple in each
direction is equivalent to freeness of the positive monoid on the
two normalized folding matrices \(b,a^{-1}\).

## From reflection words to the two steps

Use the [reflection model](fold-reflection-normal-form.md), with
\(S,T,U\) in cyclic order. Starting at a color \(i\), move forward for
\(P\) and backward for \(Q\). The list \(L\) of colors visited **before**
each move is `route i w`. Write \(j\) for the finish. Adjacent colors of
\(L\,j\) differ. Every reduced reflection path has such an encoding.

Set \(z=-t,\ u=-t^{-1}\), so \(zu=1\). Choose the column vectors

\[
 v_S=(1,-1,0)^t,\qquad v_T=(0,-1-z,z)^t,\qquad v_U=(1,-z,0)^t .
\]

These are negative eigenvectors for the three reflections. Take the
three moving frames
\[
 F_S=(v_S,v_T,u v_U),\quad F_T=(v_T,v_U,v_S),\quad
 F_U=(v_U,z v_S,v_T).
\]

[`move`](../Proofs/CompassMove.lean) checks the six one-step identities.
[`transfer`](../Proofs/CompassPath.lean) gives their product

\[
 u^{a}\operatorname{eval}(L)F_j=F_i B_w(u),
 \qquad 3a+\operatorname{index}(i)
    = |w|+\#P(w)+\operatorname{index}(j).
\]

Here \(a\) counts ascents for \(S<T<U\), indexed \(0,1,2\).
Every frame has nonzero determinant and \(X\mapsto u\) is injective.
A path closes exactly when \(3\mid |w|+\#P(w)\). For a closed word
write \(h=(|w|+\#P(w))/3\). Then
[`power_iff`](../Proofs/CompassCriterion.lean) identifies
\(\operatorname{eval}(L)^k=I\) with \(B_w^k=X^{hk}I\).

In particular, nonfaithfulness gives a closed word \(w=s d\) of odd
length at least three, with final bit \(d\) and \(B_w^2=X^{2h}I\).
The last column of \(P\) and the middle column of \(Q\) are
\(-X e_0\) and \(-e_0\), respectively. Reading the corresponding
off-diagonal entry of \(B_{s d s} B_d\) gives \(f_{s d s}=0\).

## From one corner zero to a kernel braid

Take any \(w\), start at \(T\), and set \(g=\operatorname{eval}(L)\).
The transported reflection \(H=gR_j g^{-1}\) has negative axis \(g v_j\).
The first column in `transfer` shows that the third coordinate of
\(u^a g v_j\) is \(z f_w(u)\).

1. If \(f_w=0\), the image of \(I-H\) is in the first two coordinates
   by [`outer_ray`](../Proofs/CompassMirror.lean), so \(H\) fixes the
   last row of the identity. It fixes the last column as well, since
   it is an involution preserving the Laurent form
   \(\operatorname{diag}(1,1,t+t^{-1})\).
2. Its first column \((p,q,0)^t\) satisfies \(p\bar p+q\bar q=1\).
   The constant coefficient on the left is the sum of the squares of
   all integral coefficients of \(p,q\). The existing
   [unit norm lemma](../Proofs/IntegralUnitPlane.lean) leaves a single
   signed monomial. Thus the plane block is diagonal or antidiagonal
   ([`plane_cases`](../Proofs/CompassPlane.lean)).
3. At \(t=1\) the three reflections commute. Hence \(H(1)=R_j(1)\).
   The last row excludes \(j=T\), and both other choices interchange
   the two axes. This forces the antidiagonal case over the Laurent
   ring itself ([`plane_swap`](../Proofs/CompassSpecial.lean)).
4. Put \(A=US=\operatorname{diag}(u,z,1)\). Then \(HA=A^{-1}H\),
   so \((HA)^2=I\). The reduced spelling of \(HA\) is
   \(L\,j\,L^{\rm rev}\,U\,S\). Its step word is
   \(w\,\operatorname{back}(w)\,PPP\), where `back` reverses the order
   and exchanges directions. This word is closed of length \(2|w|+3\).
   The existing reflection decoder applied to its square produces
   `witness w`. The decoder proves nontriviality in the braid group.

The relation also recovers the zero. Comparing the first column of
\(HA=A^{-1}H\) forces \(H_{00}=H_{20}=0\). As \(I-H\) factors
through \(g v_j\), its entries \(1,0\) in those two positions force
the third coordinate of \(g v_j\) to vanish. See
[`corner_of_conjugate`](../Proofs/CompassConjugation.lean) and
[`loop_square_iff`](../Proofs/CompassLoop.lean).

The [eight-occurrence bound](fold-turn-mass.md) on the odd root now
applies to any corner zero. The open path \(L\) has at least four
occurrences of \(T\), at least three of the terminal color \(j\), and
at least four of the remaining color. In particular \(|w|\ge 11\).

## Other equivalent formulations

[`faithful_iff_free_monoid`](../Proofs/CompassFree.lean) is equivalent
to freeness of the positive monoid on \(P,Q\). Under faithfulness,
equality even up to nonzero polynomial factors forces identical words.
One can first compare words of equal weight using the frames and
the reduced-word decoder. To remove the weight condition, compare
\(l d r\) with \(r d l\) for each of the two bits \(d\).

[`column_inj` and `faithful_iff_return`](../Proofs/CompassColumn.lean)
give a projective first-column version. Proportional transported axes
give equal reflections by the square-zero obstruction for isometries.
Their reduced palindromes recover the words.

## Verification

Import `Proofs.CompassPivotCertificate` for the cyclic criteria or
`Proofs.CompassObstructions` for the corner tests alone. The new
modules were checked individually with Lean 4.36.0. Focused
`leanchecker -v` replays passed for `Proofs.CompassCorner`,
`Proofs.CompassCoefficient`, `Proofs.CompassSlope`,
`Proofs.CompassStretches` and `Proofs.CompassObstructions`.
The axiom audit for `faithful_iff_corner`, `loop_square_iff`,
`witness_spec` and `faithful_iff_remaining` lists only `propext`,
`Classical.choice` and `Quot.sound`. This is a reduction. Neither
alternative in `Challenge.lean` has been discharged.
