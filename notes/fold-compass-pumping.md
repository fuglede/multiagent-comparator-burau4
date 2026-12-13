# Shortening all runs at once

Import [`Proofs.CompassRunStrata`](../Proofs/CompassRunStrata.lean).
The results are Lean proofs in `Burau4.Compass` for the
[binary words](fold-compass.md). A template \(l\) is a list of \(k\)
pairs of a direction and a natural length \(n_a\). Its expansion
\(w\) is `writeRuns l`. No maximality or alternation is required.

Define
\[
                    R(k)=6(26k+2)^{k+1}.
\]
[`small_template`](../Proofs/CompassTemplate.lean) gives a template
in which every length is **strictly below** \(R(k)\). It preserves
the directions, the zero positions and all lengths modulo six.
No length increases. The new word passes each of the following
tests that the input passed.

1. The corner \((B_w)_{00}\) vanishes identically.
2. The word is an odd square, meaning it is closed, has odd length
   and satisfies \(B_w^2=X^{2h(w)}I\).

Furthermore, if any length reaches \(R(k)\),
[`progression`](../Proofs/CompassProgression.lean) gives a nonzero
vector of nonnegative increments divisible by six. Subtracting it
once or adding it any number of times preserves the indicated tests.
For an odd square, **the total increases of P and Q are equal**.
There is no assertion here that a solution exists.
The [four-line argument](fold-compass-rays.md) gives a stronger
necessary condition on the increments. It also bounds the parameter
of a single zero when that condition fails.

## Preserving cancellations

Use \(D=1-X+X^2\). The [six-step](../Proofs/CompassSixStep.lean)
and [triple-step](../Proofs/CompassTriples.lean) identities have
the common form
\[
                D\,B_{d^{6x}}=U_d+X^{6x}V_d
\]
for fixed matrices of entry degrees at most two. They are
\((U,DI-U)\) for P and \((DI+J,-J)\) for Q in the
[two-slot notation](fold-compass-slots.md).

Write \(n_a=6x_a+r_a\), with \(0\le r_a<6\). Change \(x_a\)
to \(y_a\). Suppose
\[
     |A-N|\le B,\qquad |A x_a-N y_a|\le B \quad\text{for all }a.
\]
Compare the two polynomial expressions term by term. A monomial
of exponent \(e\) moves to one with the same coefficient and
exponent \(e'\). In a single cleared run,
\[
               |A e-N e'| \le (2+6+5)B=13B .
\]
The three terms come from the projector, the varying power of \(X\)
and the fixed remainder. The error adds under multiplication. Hence
all entries of \(D^k B_w\) have bound \(13kB\). For a closed word
the same bound applies to \(D^k X^{h(w)}\), using
\(3h(w)=|w|+\#P(w)\). See [`Band.matrix` and `Band.target`](../Proofs/CompassRoundWord.lean).

If \(26kB<N\), every original exponent has at most one possible
new exponent. All terms that canceled still cancel, even if
different original exponents merge. [`Near.transfer`](../Proofs/CompassRound.lean)
formalizes this by expressing the new polynomial as a linear sum
over the original coefficients. The map on exponents need not be
additive on all integers. Use this lemma on the corner, or compare
the two sides of the trace equation
\(\operatorname{tr} B_w=X^{h(w)}\). The [trace criterion](../Proofs/CompassTrace.lean)
applies because closure and parity are preserved. Cancel \(D^k\).

## Finding a common displacement

Set \(M=26k+2,\ B=M^k,\ N=MB\). For \(s=0,\dots,B\) record the
\(k\) integers
\[
                  \left\lfloor ((s x_a)\bmod N)/B\right\rfloor .
\]
Each lies between zero and \(M-1\). There are \(B+1\) samples and
only \(B\) boxes, so two samples \(i<j\) agree. This is the proof of
[`boxes`](../Proofs/CompassBuckets.lean). It uses the pigeonhole
principle without enumerating the boxes.

Put \(t=j-i\) and
\[
       \delta_a=\left\lfloor jx_a/N\right\rfloor
                     -\left\lfloor ix_a/N\right\rfloor .
\]
Then \(|t x_a-N\delta_a|\le B\), and \(\delta_a\ge1\) if
\(x_a\ge N\). For \(x_a>0\), \(j<N\) gives \(\delta_a<x_a\).
Thus the contraction \(y_a=x_a-\delta_a\) with \(A=N-t\)
satisfies the required bounds. Minimizing length among solutions
with the same template constraints proves `small_template`.

For the forward step from \(x_a+s\delta_a\) to \(x_a+(s+1)\delta_a\)
take the new denominator \(N+st\) and numerator \(N+(s+1)t\).
The error numerator remains \(t x_a-N\delta_a\) and the denominator
only grows. This proves propagation for every \(s\ge0\).

## Directional imbalance

Delete all multiples of six, leaving the word \(r\) of remainders.
The [six-step scan](../Proofs/CompassOppositeSlots.lean) shows
\(M(w)-\#Q(w)=M(r)-\#Q(r)\), where \(M\) here denotes the first
moment. For any square with \(p=\#P(w)\), \(q=\#Q(w)\),
\[
                     2(p-q)=3(M(r)-\#Q(r)-1).
\]
In particular, two square solutions with the same template residues
have equal imbalance. The exact [pair correction](fold-compass-symmetry.md)
also gives, with \(b=\#Q(r)\),
\[
     2(p-q)+6b+\mathrm{spread}(r)+12\,\mathrm{badPairs}(r)=2b^2 .
\]
See [`Square.residue_identity` and `Square.equal_growth`](../Proofs/CompassResidues.lean).

## What remains

[`faithful_iff_closedRuns` and `faithful_iff_openRuns`](../Proofs/CompassRunStrata.lean)
give two alternatives. At each fixed \(k\) both sets are finite,
with length at most \(k R(k)\). The [pairing argument](fold-compass-swaps.md)
gives the lower limits.

* Rule out trace equality on `closedRuns k` for every even \(k\ge10\).
  Here \(k\) counts cyclic changes. These sets retain the
  [two-slot constraints](fold-compass-slots.md) on a shortest witness.
* Rule out a zero corner on `openRuns k` for every \(k\ge5\).
  Here \(k\) counts linear runs.

The bounds grow rapidly. They control run lengths in a shortest
witness while leaving \(k\) unbounded. A proof uniform in \(k\)
or a specific solution is still needed.

## Checks

Individual module checks used Lean 4.36.0. Focused `leanchecker -v`
replays passed for `CompassGapsParity`, `CompassMatching`,
`CompassSwitches`, `CompassPartitions`, `CompassOpenTurns`,
`CompassPump`, `CompassProgression`, `CompassTemplate` and
`CompassRunStrata`. The main bounds, progression, template theorem
and both equivalences list only `propext`, `Classical.choice` and
`Quot.sound` in the axiom audit. No word search was used.
