# Two integer scans for a line return

**Lean-verified reduction and lower bounds.** Use the [binary matrices](fold-compass.md)
\(P,Q\), and set \(B_w=\prod_{d\in w}d\) in word order. A return means
\(B_w v_P\) is proportional to \(v_P=(1,-X,X)^t\). Words consisting only
of P's always return. For every other return, [`Carries.seven`](../Proofs/CompassLineCriteria.lean)
proves
\[
             q=\#Q(w)\ \ge 7,\qquad N=|w|\ \ge 19 .
\]
Both bounds count steps in the binary line test.
The proof uses the first derivatives at both \(1\) and \(-1\), a
six-direction path inequality, and the length bound for reflection relations.
The [additional scan at a cube root](fold-compass-nine.md) raises
the Q bound to eight. Its proof uses the equality case at seven below.
The [independent block bounds](fold-compass-cusp.md) also constrain
the distribution of lengths in minimal returns. If two disjoint
constant blocks leave only \(n\) other letters, the smaller block
has length at most \(n+12\).

Import `Proofs.CompassLineCriteria` and open `Burau4.Compass.OpenSlot`.
The main equivalence is [`faithful_iff_lines`](../Proofs/CompassLineCriteria.lean).
Write \(\delta=1-X+X^2\), \(L(w)=(1,1,X)B_wv_P\), and let \(a\)
be `scanShift w` defined below. Then
\[
 \rho\text{ is injective}
 \ \Longleftrightarrow\
 \forall q\ge 7,\ \forall w\in\mathrm{lineFamily}(q),\
        L(w)\ne (-1)^N X^a\delta.
\]
Each family is finite. The number \(q\) is unbounded.

## Recognizing a return from one polynomial

The [line criterion](fold-compass-line.md) reduces nonfaithfulness
to existence of a return containing Q. For the recognition step,
write \(g^*(X)=g(X^{-1})\). [`carries_iff_norm`](../Proofs/CompassLineNorm.lean)
proves that a return is equivalent to \(L(w)L(w)^*=\delta\delta^*\).
In fact the lemma works with either input axis. The
[energy identity](../Proofs/CompassEnergySplit.lean) for the part of
the column off the P axis gives this equivalence, using
[anisotropy](../Proofs/CompassEnergyZero.lean) to recover vanishing
of the column from zero energy. Lean clears the Laurent denominators.

For a return write \(B_w v_P=fv_P\), so \(f\) is a polynomial and
\(L(w)=f\delta\). The constant coefficient of \(ff^*=1\) is the
sum of squares of all coefficients of \(f\). The sign follows from
\(L(w)(1)=(-1)^N\). Thus \(f=(-1)^N X^a\). The converse follows
from the norm criterion. Differentiation gives
\[
                  M=(-1)^N L(w)'(1)=a+1 .
\]
The [integer scan](../Proofs/CompassScan.lean) computes \(M\).
[`carries_iff_predicted`](../Proofs/CompassLinePhase.lean) uses
\(a=\max(0,M-1)\) to test one predicted polynomial.

## The path at \(1\)

Record the residue of \(\#P-\#Q\) modulo six strictly before each
Q, reading left to right. Think of these residues as directions at
multiples of 60 degrees. Write \(H_i\) for the counts. At a return
the normalized column at \(1\) is \((1,-1,1)^t\), which makes
the path closed,
\[
           t=H_0-H_3=H_2-H_5=H_4-H_1 .
\]
Set \(x=H_2+H_5,\ y=H_0+H_3,\ z=H_1+H_4\), and
\(D=(x-y)^2+(y-z)^2+(z-x)^2\). Let \(K\) count pairs of directions
in word order where the second exceeds the first by one or two modulo six.
The [pair identity](../Proofs/CompassPairs.lean) gives
\(3(a+q)=2q^2-D-12K\). In particular
[\(a\equiv q\bmod 4\)](../Proofs/CompassSixArea.lean), since the
three widths have the same parity.

The [path inequality](../Proofs/CompassHexTriangle.lean) is
\[
   4K\ \ge\ xy+yz+zx+t^2 .
\]
[Remove any pair of opposite steps](../Proofs/CompassHexCut.lean),
say \(i\) then \(i+3\). The right side drops by four times
the number of remaining steps of directions \(i+1,i+2\).
Each contributes at least one pair to the drop in \(K\). In a
closed path with no opposite steps, the only nonempty possibility
has equal multiplicities on an alternating triangle. For counts
\(b,c,d\) on such a triangle the cyclic pair count is at least
\(\min(bc,cd,db)\), by induction on the list. This finishes the
inequality. Substitution gives [`Carries.area`](../Proofs/CompassHexMoment.lean),
\[
                6(a+q)+D+6t^2\le 2q^2 .
\]

## Constraints on every subpath

Use the first two directions as a lattice basis. Direction 2 has
coordinates \((-1,1)\), and directions 3 through 5 are the negatives
of the first three. For a block \(u\) write \(d(u)\) for its total
displacement. Define \(A=xy+yz+zx-2K\) on any direction list.
[The concatenation formula](../Proofs/CompassHexArea.lean) is
\[
               A(uv)=A(u)+A(v)-\det(d(u),d(v)).
\]
Thus on a closed walk \(A\) is signed area in lattice triangle units,
positive clockwise. The [exact moment formula](../Proofs/CompassClosedPieces.lean)
is \(M-1+q=2A\), even before assuming a return.

* For two adjacent blocks \(u,v\) in the direction list, put
  \(J=\det(d(u),d(v))\). [Swapping them](../Proofs/CompassHexWedge.lean)
  decreases \(K\) by \(J\) and preserves all six counts. The
  inequality for balanced paths applies to the reordered list
  directly. [The stronger bound](../Proofs/CompassBlockArea.lean) is
  \(6(a+q)+D+6t^2+24J\le 2q^2\).
* If a contiguous block of \(j\) directions is closed, remove it.
  The remaining walk is closed too, and the two areas add.
  [Applying the bound to both pieces](../Proofs/CompassClosedPieces.lean)
  gives \(3(a+q)\le j^2+(q-j)^2\).

At \(q=7\) a minimal return must have \(a=7\) and equality in the
original area bound, as shown below. Hence every ordered triple of
vertices has \(J\le0\), and no closed block with \(0<j<7\) is
possible since \(j^2+(7-j)^2\le37<42\). The path has no repeated
vertex except at closure. Collinear consecutive steps are allowed.

## Recovering individual runs

Choose a return containing Q minimal in the two letter counts. Such
a return exists below every example in the coordinatewise order,
by [`Carries.minimal`](../Proofs/CompassMinimalLine.lean).
It begins and ends in Q. For \(w=l\,d^n r\) with \(n>0\), put
\(A=B_r v_P,\ B=\operatorname{adj}(B_l)v_P\). The column \(d^n A\)
is projectively equal to \(B\). Use \(L_d=v_d u_d\) from the
[line construction](fold-compass-line.md). Write \(Z=(\delta I-L_d)A\).
Consider the two polynomials
\[
 (u_d A)^2,\quad (\lambda Z_0)^2+Z_1^2+(XZ_2)^2,
 \qquad \lambda=1\ (d=P),\quad\lambda=X\ (d=Q).
\]
The first is nonzero by the signs at \(-1\). If the second vanishes,
the whole run can be deleted, which contradicts minimality
([`MinimalLine.plane`](../Proofs/CompassMinimalLine.lean)).
Under the step \(d\), [one polynomial is multiplied by \(X^2\)](../Proofs/CompassRunRatio.lean)
and the other is fixed. It is the second that grows for P and the first for Q.
Let \(s_d\) be the degree of the growing one minus that of the fixed one.
Both are homogeneous quadratics, so the difference survives projective scaling.
[`recover_run`](../Proofs/CompassRunRecover.lean) proves
\[
                      2n=s_d(B)-s_d(A).
\]
This determines the length without knowing a residue class. All runs
and positive subruns of a minimal return must pass this test simultaneously.

For a suffix column \((f,b,c)^t\), the maximum degree of \(f,b,Xc\)
[never decreases](../Proofs/CompassSuffixHeight.lean) on prepending
letters. Its final value is \(a+2\). After prepending \(P^n\),
the coordinates satisfy
\[
               X^{n+1}\mid Xf+b,\qquad X^n\mid b+c .
\]
If \(n>a+2\), both vanish. This puts the column on the P axis
and contradicts minimality. See [`MinimalLine.p_bound`](../Proofs/CompassUniformGap.lean).

## The signs at \(-1\)

Read from right to left. At \(-1\) the step matrices are signed
permutations. Up to overall sign, there are just four possible suffix
columns. The [transition table](../Proofs/CompassLineSigns.lean) lists
the new state and the increment of \(-v(-1)^t v'(-1)\), where
\(v=B_r v_P\) is the current suffix column.

| State | Representative | P | Q |
|---|---|---|---|
| A | \((1,1,-1)\) | A, 0 | B, 1 |
| B | \((-1,1,1)\) | D, 2 | D, 1 |
| C | \((1,-1,1)\) | B, 2 | C, 3 |
| D | \((1,1,1)\) | C, 4 | A, −1 |

A return starts and ends at A. The initial derivative expression is
2 and the final one is \(2+3a\), so the total increment is \(3a\).
Call a P step idle when taken at A. Write \(I\) for their count,
\(p=N-q\), and \(e,b,c\) for the numbers of Q steps taken at D, B, C.
[`q_balance` and `active_exact`](../Proofs/CompassSignCount.lean) give
\[
       q=2e+b+c,\qquad 8(p-I)+6b+10c=9a+q .
\]
For the second identity, add the change of a potential with values
\((4,0,-2,2)\) to three times each increment.

In an idle run the two divisible coordinates above also vanish at
\(-1\), so [the run has length at most \(a+1\)](../Proofs/CompassIdleGap.lean).
Such a run must lie between an entry to A and the next departure.
The two boundary letters are Q. Consequently \(I\le(e-1)(a+1)\).
Putting \(u=\lfloor q^2/3\rfloor-q\), the area inequality gives \(a\le u\),
and [`MinimalLine.sign_bound`](../Proofs/CompassSignBudget.lean) proves
\[
     N\le q+(\lfloor q/2\rfloor-1)(u+1)+\lfloor(9u+q)/8\rfloor .
\]

## Excluding small returns

* A return commutes with \(P^3\). The words \(P^3w,wP^3\) are
  distinct and have equal weight. Cancelling the common initial
  reflection produces a nonidentity kernel spelling of length
  \(2(N+2)\). The [fourteen occurrences per color](fold-turn-mass.md)
  imply [\(N\ge19\)](../Proofs/CompassRelationLength.lean).
* If \(0<q\le5\), the [area bound](../Proofs/CompassShortArea.lean)
  forces \(q\ge4\) and \(a\le1\). At \(q=5\), use \(t^2\ge1\)
  and \(D=8\). A suffix ending in Q of height at most three has
  [at most three letters](../Proofs/CompassShortSuffix.lean), by
  inspecting three coefficients. This excludes the case.
* At \(q=6\) the shift is 2 or 6. The smaller gives \(N\le15\).
  The larger forces \(D=t=0\) and all six directions occur once.
  A gap \(QP^7Q\) repeats a direction, so the idle run bound drops
  to six. If \(e=3\), then \(b=c=0\) and \(8(p-I)=60\), impossible.
  Thus \(e\le2\). The same equations give \(p-I\le6\) and \(I\le6\),
  contradicting \(N\ge19\). See [`MinimalLine.seven`](../Proofs/CompassSixGap.lean).
* At \(q=7\), the [remaining equality case](../Proofs/CompassSignSeven.lean)
  has \(a=7,\ D=8,\ t^2=1,\ K=4\). The alternative \(a=3\) violates
  the sign counts and the lower bound on length.
  [The nine-state argument](../Proofs/CompassNineEight.lean) then
  forces \(3N\le56\), contradicting \(N\ge19\).

## Verification and scope

The modules were checked individually with Lean 4.36.0. Focused
`leanchecker -v` replays passed, including `CompassHexTriangle`,
`CompassRunRecover`, `CompassRelationLength`, `CompassSixGap`,
`CompassSignSeven`, `CompassHexWedge`, `CompassBlockArea`,
`CompassHexArea`, `CompassClosedPieces` and `CompassLineCriteria`.
The axiom audit of
`faithful_iff_lines`, `Carries.seven`, `MinimalLine.at_seven`,
`MinimalLine.unique`, `carries_iff_norm`, `relation_length`,
`shift_area`, `MinimalLine.clockwise` and `MinimalLine.simple`
lists only `propext`, `Classical.choice` and `Quot.sound`.
The test still requires an argument for unbounded \(q\) or an
explicit return. Neither theorem in `Challenge.lean` is proved here.
