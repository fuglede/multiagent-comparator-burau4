# A ten-letter lower bound and Laurent coefficient tests for Burau faithfulness

The results here are Lean-checked. They strengthen the
[HNN lower bound](fold-hnn-orbit.md) from six to ten stable letters.
They also give a criterion at arbitrary length. Neither challenge
target is settled.

## Statements

* [StableTen](../Proofs/StableTen.lean) proves
  `Burau4.FoldingHNN.spell_length_ge_ten`. Write the folding group
  as \(F(a,b)\) and the vertex group as \(H=\langle a,b^{-1}ab\rangle\).
  If \(h_0 b^{\epsilon_1}h_1\cdots b^{\epsilon_n}h_n\) is nontrivial
  with identity integral Burau matrix, \(n\ge10\). Here \(h_i\in H\)
  are arbitrary and each \(\epsilon_i=\pm1\). The spelling need not
  be reduced. `stable_length_ge_ten_of_kernel` uses the repository's
  HNN reduced-word type.
* [TurnIntervals](../Proofs/TurnIntervals.lean) proves
  `Burau4.TurnCollection.faithful_iff_admissible`. Faithfulness is
  equivalent to \(\operatorname{matrixPath}(l)\ne I\) for every reduced
  list of turns passing the executable integer test `admissible`.
  [TurnDecoder](../Proofs/TurnDecoder.lean) proves
  `unfaithful_of_path`, which takes a nonempty reduced list and an
  exact matrix identity and gives the existential unfaithful target.
  There is no upper bound on the number of turns, internal factors,
  or exponents.
* [TurnWindow](../Proofs/TurnWindow.lean) strengthens the criterion in
  `Burau4.TurnCollection.faithful_iff_splits`. One can additionally
  require matching signed Laurent coefficients across every split
  at every cyclic cut.

## Normalization and the decoder

Use the [integral reflection frame](fold-half-turn-trace.md). Set
\(s=t+t^{-1}\), \(p=s-1\), \(q=1-t\) and \(\bar t=t^{-1}\). Write
\[
 A=\operatorname{diag}(-t^{-1},-t,1),\qquad
 E=\begin{pmatrix}1&0&0\\0&p&s\bar q\\0&q&-p\end{pmatrix},
 \qquad E_k=A^k E A^{-k}.
\]
The swap \(S\) exchanges the first two axes. The folding matrices are
\(A,SE\). A turn with index list \(w=[k_1,\ldots,k_r]\) is
\(X_w S\) where \(X_w=E_{k_1}\cdots E_{k_r}\).
`matrixPath` multiplies turns in written order. `Reduced` requires
each list to be nonempty with successive indices distinct. Indices
across a swap need no comparison.

In the abstract [reflection extension](../Proofs/ReflectionNormalForm.lean)
move powers of \(a\) to the right using conjugation and
\(a^m S=S a^{-m}\). A vertex word costs no swaps because
\(b^{-1}ab=E a^{-1}E\) in the corresponding abstract notation.
A stable letter of either sign costs one. [TurnCollection](../Proofs/TurnCollection.lean)
collects the spelling into turns, a final segment, and a residual axis
power. At \(t=1+\epsilon\) with \(\epsilon^2=0\), each \(E_k\) and \(S\)
preserves the set of vectors \((1,1,z\epsilon)\). An axis power
preserving this set has exponent zero by its second diagonal entry.
This is [TurnDrift](../Proofs/TurnDrift.lean).

A kernel word now allows the final segment to rotate to the front.
Equal consecutive indices within a segment cancel. In a shortest
nontrivial kernel spelling, an empty segment would allow two swaps
to cancel cyclically. The zero-swap case is excluded by the plane
degree calculation below. At \(t=1\) the first two axes are exchanged
exactly by the swaps, so the count must be even. See
[TurnBound](../Proofs/TurnBound.lean), especially `collected_path`.

For the converse, act on stacks of pairs \((k,b)\in\mathbb Z\times
\{0,1\}\). The axis increments every index, the swap negates all
indices and complements the bits, and the edge toggles \((0,0)\)
at the front. Stacks starting with two copies of that label are
fixed by the toggle to make it an involution on all stacks.
The conjugated edge toggles \((k,0)\). In a reduced path acting on
the empty stack every such operation inserts a label. A swap
puts the preceding segment on the other side. Thus the abstract
element is nontrivial. An identity matrix forces even parity in
the reflection extension by the determinant, so the element comes
from the folding group and gives a nontrivial braid.

## Comparing four turns against two

[TurnDegrees](../Proofs/TurnDegrees.lean) uses the outward degrees
\((\deg f,\deg \bar f)\), writing their sum as the width. For a
nonempty reduced segment let \(i=k_1\), \(j=k_r\) and put
\[
 H=r+\sum_{a=1}^{r-1}\max(0,k_a-k_{a+1}),\qquad
 L=r+\sum_{a=1}^{r-1}\max(0,k_{a+1}-k_a).
\]
In particular \(H-i+j=L\). The two tables for the plane entries are
\[
 X_w S=\begin{pmatrix}0&1&0\\d&0&b\\c&0&e\end{pmatrix},\qquad
 \begin{pmatrix}H&H+j\\H-i&H-i+j\end{pmatrix},\qquad
 \begin{pmatrix}L&L+1-j\\L-1+i&L+i-j\end{pmatrix}.
\]
At each join the two competing degrees differ by the nonzero
index difference, with opposite signs at the two ends. This proves
the tables inductively. Inversion reverses the segment and swaps
\(H,L\). All plane entries have positive width, and their widths
in row order are \(W,W+1,W-1,W\) for \(W=H+L\).

Suppose six turns multiply to identity. Equate entry \((1,1)\) of
the first four with that of the inverse of the last pair, numbering
coordinates from one. With primes denoting entries of inverse
segments, this gives
\[
 d_2 d_4 + b_2 e_3 c_4 = d'_6 .
\]
The width of \(b_2 e_3 c_4\) is exactly \(W_2+W_3+W_4\).
The two endpoint bounds from the difference on the right give
\[
 W_2+W_3+W_4
 \le \max(H_2+H_4,L_6)+\max(L_2+L_4,H_6)
 < W_2+W_4+W_6.
\]
The strict inequality uses positivity of both outward degrees of
each diagonal entry. Thus \(W_3<W_6\). A rotation through three
turns gives \(W_6<W_3\). [SixTurns](../Proofs/SixTurns.lean) checks
this comparison as well as the two- and four-turn exclusions.
This is a statement about products of actual normalized turns.
It does not exclude arbitrary orthogonality hexagons in a larger
graph of Laurent vectors.

## Comparing five turns against three

Substitute \(t=-z\). Write \(B=H+j\) and \(C=H-i\). In the plane
the degrees of \(d,b,c,e\) are \(H,B,C,L\), with \(B+C=H+L=W\).
Passing to the inverse segment interchanges \(H,L\) and fixes \(B,C\).

[TurnLeading](../Proofs/TurnLeading.lean) proves that the four
leading coefficients have the form \(a,a,-a,-a\), with \(a\ne0\).
The four coefficients one degree lower are those same numbers
multiplied by a **common positive integer** \(k\). For a single
reflection \(a=-1\) and \(k=1\). Joining two segments makes two
products compete in each entry. The second product has opposite
leading coefficient and its degree relative to the first is
the last index on the left minus the first on the right. Thus the
new ratio is the sum of the old ratios, minus one exactly when
the index difference has absolute value one. It stays positive.

Suppose a cyclic octuple of turns has identity product. Use subscripts
\(0,\ldots,7\) modulo eight. Compare turns \(7,0,1,2,3\) with the
inverse of \(4,5,6\). The first diagonal entry gives
\[
 b_0 e_1 e_2 c_3 + d_0 b_2 c_3 + b_0 c_1 d_3 = b'_6 c'_5.
\]
Write \(U\) for the degree of the first term minus the degree on
the right. Write \(g_1,g_2\) for the degree of the first term minus
those of the second and third terms, respectively. Then
\[
 U=B_0+L_1+L_2+C_3-B_6-C_5,\qquad
 g_i=B_{i-1}+L_i+C_{i+1}-H_{i-1}-H_{i+1}.
\]
The two shorter terms lack \(k_1\) and \(k_2\), respectively, in
their coefficient ratios. If \(U>1\), one shorter term alone
cannot cancel both top coefficients of the first term. Thus
\[
 g_1\le1,\qquad g_2\le1,\qquad \min(g_1,g_2)\le0 .
\]
[LaurentPair](../Proofs/LaurentPair.lean) proves this cancellation
principle as \(\text{four_terms}\).

Let \(V\) denote \(U\) on the reversed inverse octuple starting at
turn 3, with each segment inverted. This is again a closed path
by conjugating the inverse product by \(S\) and rotating. The two
gaps transform to \(\bar g_i=W_i-g_i\) in reverse order. Denote
rotations by subscripts, so \(U_0=U\). Direct addition gives
\[
 V_{-1}+V_1=U_0+\bar g_1+\bar g_2 .
\]
If \(U_0>1\) is at least as large as both neighbors, both barred
gaps are at least one and one is at least two. The displayed sum
then forces **both** neighbors above one. The reversed comparison
at each neighbor now gives \(\bar g_1\le1\) and \(\bar g_2\le1\),
a contradiction. The same argument applies with directions exchanged.

Consequently the alternating cycle \(U_0,V_1,U_2,V_3,U_4,V_5,U_6,V_7\)
has maximum at most one. But the four even \(U\)'s sum to
\(\sum_i L_i\ge8\). [EightTurns](../Proofs/EightTurns.lean) formalizes
this contradiction as `eight_ne`. It uses no restriction on segment
lengths or index sizes.

## Arbitrary lengths

[TurnTies](../Proofs/TurnTies.lean) tracks a column vector with
degrees \((z+x,z+y,z)\). At the high end a turn gives, when \(x\ne j\),
\[
 g=H-i+\max(x,j),\qquad
 (x',y')=(y-g,i),\qquad z'=z+g .
\]
Both relevant sums have a unique largest term. Since \(g\ge L>0\),
any complete run without a tie certifies nonidentity. At the other
end substitute \((1-i,1-j,L,H)\) for \((i,j,H,L)\). The action runs
right to left. Every starting pair is realized by monomials, and
any cyclic cut of an identity is an identity. Hence every pair at
each cut and each end must encounter a tie. A tie only means that
the comparison stops.

In particular `opposed_triples` gives two necessary inequalities.
In each linear cut some consecutive triple \(a,b,c\) with at least
one turn still to its right has \(j_a+L_b\le i_c\). Another such
triple has \(i_c+H_b\le j_a\). These exclude, for instance, all
nonempty reduced paths whose segments start and end at a common
index, regardless of the internal excursions or number of turns.

To eliminate the universal slope quantifier, observe that the
outgoing second slope is fixed after one step. After two steps
\(b,c\) the first slope fills the half-line
\(( -\infty, i_c-L_b ]\). Prepending \(a\) sends that first slope
\(x\ne j_a\) to \(K-\max(x-j_a,0)\) with \(K=i_b-L_a\). This gives
a finite integer interval. For each further turn, the image of
a nonempty interval \([u,v]\) is
\[
 [K-\max(v-j,0),\quad K-\delta],\qquad
 \delta=\begin{cases}1&u=j,\\ \max(u-j,0)&u\ne j.\end{cases}
\]
A reversed interval is empty. The correction at \(u=j\) accounts
for the forbidden input. `reach_spec` proves exact reachability,
including the converse. `allTied_iff` certifies the finite test for
all slopes and cuts.

[TurnHeight](../Proofs/TurnHeight.lean) uses \(t=-1\) on the projective
line represented by \((1+2n,-1+2n,-2n)\). A turn of even segment
length sends \(n\) to \(-n\) and an odd one sends it to \(n-1\).
An identity must fix both 0 and 1. This test and the interval test,
together with even length at least ten, form `admissible`.

## Keeping two coefficients through ties

A window \((n,a,b)\) certifies an upper degree bound \(n\) and the
coefficients \(a,b\) at degrees \(n,n-1\) after substituting \(t=-z\).
Either or both can vanish. Keep the bound in that case, since the
coefficient at \(n-2\) is unknown. To add windows take the larger
bound and add coefficients at its two positions, reading zero above
the smaller bound. Each twisted atom's nonzero plane entries have
windows \((m,s,s)\) with \(s=\pm1\), so multiplication sends
\((n,a,b)\) to \((m+n,sa,s(a+b))\). This gives an integer recurrence
with a fixed number of registers independent of the Laurent span.

`Windows.check_of_identity` tests the action on any monomial triple.
For a path \(P Q\) with identity matrix, \(P\) and \(Q^{-1}\) must
act identically on such a triple. Compare the output windows at the
larger bound and one degree below it in each coordinate.
`Windows.compare_of_identity` proves that comparison, without a
reducedness hypothesis. `Windows.allSplits` uses input \((1,1,1)\)
on every split at every cyclic cut.

## Limits and checks

[TurnExample](../Proofs/TurnExample.lean) verifies the following calibrations.
Write \(U=[[0],[0],[1],[1],[0],[0],[1],[1]]\).
It forces every tie test to stop, but moves height zero to \(-8\).
Let \(V=U\mathbin{+\!+}[[0,1]]\). The concatenation of two copies
of \(V\) passes `admissible`. At \(t=3\) in \(\mathbb F_7\)
the matrix of \(V\) is
\[
 \begin{pmatrix}0&0&5\\0&4&0\\6&0&0\end{pmatrix}.
\]
Its square has first diagonal entry 2. Rotating the doubled list
left by three turns and acting on \((1,1,1)\) gives windows
\((21,0,2),(23,0,2),(22,0,-2)\). Here only the second coefficients
reveal the discrepancy (`second_detects`).

For \(P=[[0],[0],[1],[0],[0,1]]\), the doubled list \(P P\) passes
`admissible` and the full forward check on \((1,1,1)\). Yet the
first coordinate of \(P\) on this vector has window \((6,1,4)\)
while that of \(P^{-1}\) has window \((7,0,0)\). They disagree at
degree six. The theorem `split_detects` checks this rejection by
the halfway comparison.

The [maximum principle](fold-turn-peaks.md) further restricts this
domain by requiring at least three runs of each sign under a family
of rational offsets.

The remaining implication is that every reduced list passing
both `admissible` and `Windows.allSplits` has nonidentity integral
matrix. Conversely even one exact identity on that domain would
give a kernel braid.

The following focused checks used the pinned Lean toolchain.

```sh
lake build Proofs.StableEight Proofs.TurnExample
lake env lean --stdin <<'LEAN'
import Proofs.StableTen
import Proofs.TurnExample
#print axioms Burau4.TurnDegrees.eight_ne
#print axioms Burau4.FoldingHNN.spell_length_ge_ten
#print axioms Burau4.FoldingHNN.stable_length_ge_ten_of_kernel
#print axioms Burau4.TurnCollection.faithful_iff_admissible
#print axioms Burau4.TurnCollection.faithful_iff_splits
#print axioms Burau4.TurnCollection.second_detects
#print axioms Burau4.TurnCollection.split_detects
#print axioms Burau4.TurnCollection.opposed_triples
#print axioms Burau4.TurnCollection.allTied_iff
#print axioms Burau4.TurnCollection.admissible_insufficient
LEAN
```

The focused build passed and the axiom audit reported only `propext`,
`Classical.choice`, and `Quot.sound`. The following individual module
replays also passed. A combined replay of all changed modules exceeded
a 12-second limit, and one multi-module invocation crashed. No full
replay or Comparator verdict is claimed.

```sh
lake env leanchecker Proofs.EightTurns
lake env leanchecker Proofs.StableTen
lake env leanchecker Proofs.TurnWindow
```
