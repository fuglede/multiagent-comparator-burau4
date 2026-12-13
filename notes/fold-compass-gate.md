# Orthogonal lines, a kernel witness and a sharp width bound

**Lean-verified partial results.** Import
[`Proofs.CompassGateAlternations`](../Proofs/CompassGateAlternations.lean)
and open `Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate`.
Use the [incidence frame](fold-compass-incidence.md) with \(t=-z\),
zero-based indices and \(G_i(k)=b^{-i}a^k b^i\). All group memberships
below refer to the free group on \(a,b\). Neither target of
`Challenge.lean` is proved.

## An exact adjacency criterion

Let \(H=\langle G_0(1),G_1(1)\rangle\) and
\(K=bHb^{-1}=\langle G_{-1}(1),G_0(1)\rangle\).
[`faithful_iff_adjacent`](../Proofs/CompassGateEdge.lean) and
[`adjacent_iff`](../Proofs/CompassGateAdjacency.lean) prove
\[
  \rho\ \text{injective}\quad\Longleftrightarrow\quad
  \forall x,\quad X(x)_{00}=0\ \longleftrightarrow\
                         x\in HbH\cup Hb^{-1}H .
\]
The right-to-left implication inside the quantifier holds unconditionally.
The remaining issue is to rule out orthogonality outside these two
double cosets. A single exception gives the explicit braid `edgeBraid x`.
`edge_witness` proves both its nontriviality and its identity Burau image.

There is a convenient height-zero version. Write \(V=X|_{z=1}\).
For \(V(x)=I\), faithfulness is equivalent to the universal rule
\[
                       X(x)_{10}=0\quad\longleftrightarrow\quad x\in KH.
\]
See [`faithful_iff_split`](../Proofs/CompassGateCriterion.lean).
To pass from the upper-left test to this rule, evaluation at one
gives \(1-j^2=0\) for the crossing exponent \(j\). Inverting the
word inverts the Laurent variable in the corner by the Hermitian form.
Choose \(x\) or \(x^{-1}\) to have height \(-1\), and multiply it on
the left by \(b\). This moves entry 00 into position 10.

## Why an extra zero produces a nonidentity braid

Use the shear \(\sigma(a)=a,\ \sigma(b)=a^{-1}b\) and
\(\tau(x)=a\sigma(x)a^{-1}\). The fixed subgroups are \(H,K\).
On matrices the two automorphisms conjugate by
\(\operatorname{diag}(z,1,1)\) and \(\operatorname{diag}(1,z,1)\).
Put
\[
 D=x^{-1}\tau(x),\qquad
 \mathrm{probe}(x)=\mathrm{foldFree}\big(\sigma(D)D^{-1}\big).
\]
If entry 10 vanishes, \(X(\tau(x))\) and \(X(x)\) have the same first
column. Hence \(X(D)\) fixes the first axis pointwise. The existing
shear lemma gives \(X(\sigma(D))=X(D)\), proving
[`probe_kernel`](../Proofs/CompassGateProbe.lean).

To test triviality in the free group, retract the group on the levels
\(G_i(1)\) onto \(H\) by erasing every other level. The
[retraction](../Proofs/CompassGateRetraction.lean) is well defined by
uniqueness of reduced Schreier words. It is
[unchanged by the shear](../Proofs/CompassGateShear.lean) since \(\sigma\)
fixes the two retained generators and conjugates each erased generator
by a word of height zero. Write \(u\) for the retraction of \(x\).
Triviality of the probe forces \(D\in H\), so \(D\) equals its own
retraction \(u^{-1}aua^{-1}\). Rearranging gives
\(\tau(xu^{-1})=xu^{-1}\). This puts \(x\) in \(KH\).
The converse follows directly from the two fixed subgroups.
See [`probe_iff`](../Proofs/CompassGateSplit.lean).

For a freely reduced signed walk \(w\) on strictly negative labels,
\(x=Y(w)\) retracts to one. Its membership in \(K\) is equivalent to
every label being \(-1\), by shifting labels up one and testing \(H\).
Thus the single equality \(X(Y(w))_{10}=0\) on such a walk with
at least one label below \(-1\) suffices for unfaithfulness.
Conversely any nonidentity kernel word can be conjugated to use labels
at most \(-2\). This proves [`faithful_iff_zero`](../Proofs/CompassGateCriterion.lean).

## Sharp width at the opposite corner

Write \(w(f)\) for highest minus lowest Laurent exponent, with
\(w(0)=0\). For any nonzero signed exponents in
\[
  x=b^{j_0}a^{k_1}b^{j_1}\cdots a^{k_n}b^{j_n},
  \qquad L=2\sum_{s=0}^n |j_s|+\sum_{s=1}^n(2|k_s|-1),
\]
[`Spelling.sharp`](../Proofs/CompassGateEquality.lean) proves
\[
 w(X(x)_{22})\le L.
\]
**Equality holds exactly when** every \(|k_s|=1\) and consecutive
\(j_s\) have opposite signs. Arbitrary powers of \(a\) at either
end leave this entry unchanged.

Read from right to left, swapping the first two coordinates when
the crossing direction reverses. Bound the heights of the three
entries of the last column by \(h\) and of its dual
\((\bar x,\bar y,z\bar c)\) by \(h'\). The width bound is \(h+h'-1\).
Each crossing raises a common bound by at most one. For the first
crossing after an oriented power \(k\), one Laurent end pays at most
\(|k|+1\), the other at most \(|k|\). The second estimate holds
because the amplified input in that direction is merely copied at
the first crossing.

While the bound is sharp, the first and last entries reach the bound
and the middle one trails by at least one at both ends. At a reversal
and a unit power the two ends gain exactly two and one, preserving
this condition. On continuing straight, the growing input at the
first end comes from the delayed coordinate. At a reversal with a
larger power the copied input at the other end comes from that
coordinate. Either costs at least one degree, which cannot be
recovered. See [`Span`](../Proofs/CompassGateSpan.lean),
[`loss`](../Proofs/CompassGateLoss.lean) and
[`Span.strict`](../Proofs/CompassGateEstimate.lean).

The Hermitian form gives \(w(X(x^{-1})_{22})=w(X(x)_{22})\).
If \(xa^ky a^l\) has identity Burau image, the two paths \(x,y\)
therefore have equal widths. [`Spelling.cut`](../Proofs/CompassGateCuts.lean)
bounds the weight \(L\) of any interval attaining equality by the weight
of its complement. At equal weights, both attain equality or both fail.

In particular, take a signed walk of length at least three
whose consecutive level differences are nonzero and
alternate in sign. Its matrix cannot be identity, regardless of
the signs of its letters. After stripping the two outer powers, closure
would equate a path attaining equality with a single crossing power
up to end factors. That power has the net crossing exponent, whose
twice absolute value is strictly smaller than \(L\).
See [`Spelling.shortcut`](../Proofs/CompassGateTravel.lean) and
[`Zigzag.detect`](../Proofs/CompassGateReduction.lean).

## An order test for the expected zeros

Write a walk as a list of levels \(i_s\) and signs \(\epsilon_s=\pm1\),
with \(Y(w)=\prod_s G_{i_s}(\epsilon_s)\). On freely reduced walks,
membership in \(KH\) has an executable test [`fits`](../Proofs/CompassGateOrder.lean).
All levels must lie in \(\{-1,0,1\}\), and after ignoring zeros every
\(-1\) must precede every \(1\). This follows by reducing a product of
two level words. Free reduction can only delete letters, which preserves
the existence of the cut between the two alphabets.
`faithful_iff_fits` says the representation is faithful exactly when
entry 10 vanishes precisely on the accepted walks. `bad_order` produces
a nonidentity kernel braid from any extra zero.

[`trim_failure`](../Proofs/CompassGateCore.lean) extracts a consecutive
nonempty subword with the same failure, first level outside
\(\{-1,0\}\) and last level outside \(\{0,1\}\). Removing any initial
\(K\) or terminal \(H\) factor only rescales the entry by a monomial.
There are also two [derivative tests](../Proofs/CompassGateMoment.lean).
Write \(f=X(Y(w))_{10}\) and \(\partial=z\,d/dz\). Then
\[
  \partial f(1)=-4\sum_s \epsilon_s i_s(i_s-1)(i_s+1).
\]
If all levels are in \(\{-1,0,1\}\), this is automatically zero, but
\[
  \partial^2 f(1)=144\sum_{\substack{r<s\\ i_r=1,\ i_s=-1}}
      \epsilon_r\epsilon_s .
\]
The second formula uses the product rule at the identity. The only
contribution from two distinct letters is twice the product of entry
12 of the first derivative at level \(1\) and entry 20 at level \(-1\).

## Exactness for six alternating blocks

[`six`](../Proofs/CompassGateSix.lean) proves the entry test
\(X(x)_{10}=0\iff x\in KH\) for **every** \(x\in KHKHKH\).
In particular there is no restriction on the lengths of the six
factors. After stripping the two outer ones we have \(H_1 K_2 H_3 K_4\).
If any belongs to both groups, absorb it into a neighbor. The
[four-block theorem](../Proofs/CompassGateFour.lean) then suffices.
There the stripped product \(hk\) has entry 10 equal to
\(X(h)_{12}X(k)_{20}\), and [triangularity](../Proofs/CompassGateTriangle.lean)
forces one of the factors into the common axis.

Otherwise write the active two-by-two matrix of factor \(r\) as
\(\left(\begin{smallmatrix}a_r&b_r\\c_r&d_r\end{smallmatrix}\right)\)
and the remaining diagonal entry as \(s_r\), a monomial. The active
indices are \(1,2\) for \(H\) and \(0,2\) for \(K\).
[`Stage.range`](../Proofs/CompassGateRange.lean) gives the widths
\[
    W_r,\quad W_r+1,\quad W_r-1,\quad W_r,\qquad W_r\ge5.
\]
At each Laurent end the four entries have the same strictly positive
ratio of the adjacent coefficient to the extreme coefficient.
[`Stage.rim`](../Proofs/CompassGateRim.lean) uses the leading-column
calculation from the [vertex argument](fold-compass-vertex.md).
Inverting the variable preserves the [normal form](../Proofs/CompassGateBar.lean).

Entry 10 is
\[
  b_1\big(d_2d_3c_4+c_2s_3a_4\big) + a_1s_2b_3c_4 .
\]
In the parentheses the first product has a strictly larger ratio at
each end, by the positive contribution from factor 3. Thus addition
can lose at most one degree at each end of the first product. Including
\(b_1\), this gives width at least \(\sum W_r-2\). The other summand
has width \(\sum W_r-W_2\), strictly smaller. This proves nonvanishing
in [`bridge`](../Proofs/CompassGateBridge.lean).

Consequently, on the three central levels, any extra zero must contain
the subsequence \(1,-1,1,-1,1,-1\). If the subsequence is missing,
cut just before each successive required level when it first appears.
This yields the six blocks above, allowing empty blocks.
See [`peel_side`](../Proofs/CompassGatePeel.lean) and
[`Failure.alternations`](../Proofs/CompassGateAlternations.lean).

## Remaining Lean targets

[`faithful_iff_candidate` and `unfaithful_iff_candidate`](../Proofs/CompassGateAlternations.lean)
combine the exposed endpoints, signed cubic, and on the central levels
the six-letter subsequence and signed pair test. A single vanishing
entry 10 on a candidate would settle unfaithfulness. The three-level
case alone does not cover arbitrary level words.

[`faithful_iff_remaining`](../Proofs/CompassGateReduction.lean)
keeps the [previous boundary filters](fold-compass-flank.md). No
cyclic rotation of the anchored walk may be a strict zigzag. Shift all
its labels down one, so the first is \(-2\) and the rest are at most
\(-2\). The unresolved assertion is that entry 10 cannot vanish on
any resulting word. A zero supplies the probe above. Walk length and
level depth are unbounded.

The [column reconstruction and square results](fold-compass-balance.md)
add restrictions to both criteria. They give an integer test at every
pair of cyclic cuts and prove the entry test on
\(K\langle G_1(2),G_{-1}(2)\rangle H\).

The 19 [Crest](fold-compass-crest.md) and 36 Gate files passed
individual Lean checks. Separate `leanchecker` replays passed for
CrestSpaced, CrestFree, GateProbe, GateCriterion, GateEdge,
GateEquality, GateCuts, GateZigzag, GateReduction, GateOrder,
GateCore, GateFour, GatePattern, GateMoment, GateObstruction,
GateRange, GateBridge, GateSix and GateAlternations, with the
`Proofs.Compass` prefix. Axiom audits of the main statements reported
only `propext`, `Classical.choice` and `Quot.sound`. No Comparator
verdict is claimed.
