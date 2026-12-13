# Determining two run lengths from the other letters

Import `Proofs.CompassSlots`. The proofs use the [binary-word
criterion](fold-compass.md) and [first moment](fold-compass-symmetry.md)
in `Burau4.Compass`. A slot is a place in a word where a run can be
extended. Fix the two letters to be inserted and both run lengths
modulo six, absorbing the residual letters into the fixed words.

For an odd square root, two missing multiples of six satisfy **one
integer equation and one quadratic equation**. At most two indices
need to be considered, with a single representative when the
quadratic vanishes identically. The same choice of witness works
simultaneously for all pairs of slots. These results constrain
arbitrarily long runs. They do not bound the number of runs.

The main implication is [`minimal_witness`](../Proofs/CompassSlots.lean).
If faithfulness fails, take a shortest odd solution, orient it so Q
is the minority, then maximize it lexicographically at fixed length and
letter counts, with Q before P. The result satisfies the earlier
stratum tests, the bounds \(m\ge7,\ |s|+m+6\le m^2\), and the
simultaneous two-run restrictions below. [`faithful_iff_slots`](../Proofs/CompassSlots.lean)
gives the exact remaining goal
\[
  \mathrm{Faithful}\quad\Longleftrightarrow\quad
  \forall m,\ \forall s\in\mathrm{reduced}(m),\
             \operatorname{tr} B_s\ne X^{h(s)} .
\]
Each set is finite and \(m\) remains unbounded.
The [pairing bound](fold-compass-swaps.md) raises the minimum
to eight. The [simultaneous shortening argument](fold-compass-pumping.md)
retains these restrictions and gives a finite set for each fixed
number of cyclic runs, even without fixing \(m\).

## Two P slots

Use fixed binary words \(l,r\) and consider
\(s=P^{6i} l P^{6j} r\) with \(i,j\ge0\). Write \(h_0=h(lr)\) and
let \(M\) be the fourth entry of `scanMoment`. Inserting six P's
anywhere preserves all four entries of the scan. Thus
[`Square.split_total`](../Proofs/CompassSixStep.lean) gives
\[
                   M(lr)=h_0+4(i+j)+1.
\]
Write \(b=i+j\) and \(x_i=X^{6i}\). Compute \(b\) from this equation.
If divisibility or nonnegativity fails there is no square. The Lean
definition `budget` uses truncated arithmetic and is exact on solutions.

Put \(D=1-X+X^2\) and \(U=vw\) as in the
[long-run argument](fold-compass-gaps.md). With \(V=DI-U\),
\[
  P^3=X^3I-(1+X)U,\qquad DP^{6i}=U+x_i V.
\]
For \(L(l)=w B_l v\), define
\[
 \begin{aligned}
 A&=\operatorname{tr}(V B_l U B_r)=D L(rl)-L(l)L(r),\\
 B&=\operatorname{tr}(U B_l V B_r)=D L(lr)-L(l)L(r),\\
 H&=D^2X^{h_0+4b}-L(l)L(r)-x_b\operatorname{tr}(V B_l V B_r).
 \end{aligned}
\]
Closure and odd parity reduce to the same conditions on \(lr\).
Under these hypotheses [`split_iff`](../Proofs/CompassSplitTrace.lean)
identifies the square relation with
\[
                 A x_i+B x_j=H,
 \qquad\text{equivalently}\qquad A x_i^2+B x_b=H x_i .
\]

### Recovering a split

For nonzero \(A,B\), put \(a=\operatorname{ord}_X A\),
\(c=\operatorname{ord}_X B\). When \(H\ne0\) put \(d=\operatorname{ord}_X H\).

* If \(H=0\) or \(6b+a+c\le 2d\), the two terms on the left must
  have equal order. Thus \(12i=6b+c-a\).
* Otherwise the smaller of the two orders is \(d\).
  Either \(6i=d-a\) or \(6j=d-c\).
* With just one nonzero coefficient its order fixes the split.
  With both zero, the equation is independent of \(i\) at fixed
  \(b\). It suffices to keep \(i=b\).

[`mem_choices`](../Proofs/CompassSplitOptions.lean) proves the order
calculation. [`options_size` and `split_exists`](../Proofs/CompassSplitBudget.lean)
give at most two indices and an equivalence for existence. Truncated
division may leave extraneous indices. The final square test is still
required.

If two distinct indices \(i,a'\) solve the equation then
\[
                       Bx_b=A x_i x_{a'}.
\]
Conversely this identity and a solution at \(i\) imply a solution
at \(a'\). This is the [product of roots test](../Proofs/CompassSplitChoice.lean).
It also works with a vanishing coefficient. A third distinct solution
forces \(A=B=H=0\) by [`SplitEquation.third`](../Proofs/CompassSplitRoots.lean).

### Imposing all same-letter choices

For a linear spelling \(p P^{6i} l P^{6j} r\) with at least one Q in
\(l\), use \(l,rp\) as the two fixed words after rotation. The rule
`Preferred` retains an allowed index with no larger alternative
detected by the product of roots test. Among actual solutions with
the specified contexts this fixes the split uniquely.

If the rule fails, moving six-step groups from the second slot to
the first gives a [lexicographically larger word](../Proofs/CompassSplitLex.lean)
with the same counts, length and square property. Applying the same
argument to the [reversed word with letters exchanged](../Proofs/CompassSplitBack.lean)
moves Q groups to the right in the original spelling, again improving
it. Thus [`Square.best`](../Proofs/CompassCanonical.lean) imposes the
two same-letter rules simultaneously. It also compares the chosen
word to all rotations and their reversals.

## One P slot and one Q slot

Now consider \(P^{6i}lQ^{6j}r\). Six Q steps leave the first three scan
coordinates unchanged and increase the last one by six. The height is
\(h_0+4i+2j\). Consequently
[`Square.cross_difference`](../Proofs/CompassOppositeSlots.lean) gives
\[
                    M(lr)=h_0+4(i-j)+1.
\]
Absorb the excess \(6|i-j|\) into the longer run's context. Call the
resulting contexts \(u,v\). The word has the form
\(P^{3k}uQ^{3k}v\), initially with \(k=2\min(i,j)\).
Allowing any natural \(k\) preserves closure and parity.

Set \(R=-J\), where \(Q^3=I+(1+X)J\), and \(W=DI-R\).
For \(y=(-X^3)^k\), the [two power identities](../Proofs/CompassTriples.lean)
are
\[
    (-1)^k D P^{3k}=U+yV,\qquad D Q^{3k}=W+yR .
\]
Expanding, [`together_iff`](../Proofs/CompassCrossTrace.lean) gives the
quadratic \(A y^2+B=H y\), now with
\[
 \begin{aligned}
 A &= \operatorname{tr}(V B_u R B_v),\\
 B &= \operatorname{tr}(U B_u W B_v),\\
 H &= D^2 X^{h(uv)}-\operatorname{tr}(V B_u W B_v)
                    -\operatorname{tr}(U B_u R B_v).
 \end{aligned}
\]
The three orders are \(a+6k,c,d+3k\) when the coefficients are
nonzero. A minimum attained at least twice gives
[at most two choices](../Proofs/CompassCrossOptions.lean), again keeping
zero in the identically zero case.

A shortest solution must use the **smallest** root index. A smaller
\(t\) is detected by \(B=A(-X^3)^k(-X^3)^t\).
[`Shortest.cross`](../Proofs/CompassShortest.lean) imposes this at every
rotation, even if a shorter word would have different residues modulo
six. [`cross_unique`](../Proofs/CompassCrossRecover.lean) proves
uniqueness of both missing lengths under this rule. Shortening and
lexicographic improvement are compatible since the latter preserves
length.

## Checks

Individual Lean checks used the pinned 4.36.0 toolchain. Focused
`leanchecker -v` replays passed for `CompassSlots`, `CompassSeven`,
`CompassGapPairs`, `CompassSplitTrace`, `CompassSplitOptions`,
`CompassCanonical`, `CompassCrossOptions` and `CompassCrossRecover`.
The main theorems use only `propext`, `Classical.choice` and
`Quot.sound` in the axiom audit. The original injectivity and
counterexample targets remain open.
