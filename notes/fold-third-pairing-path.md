# The third-pairing criterion along reduced HNN paths

Use the folding group \(F=F(a,b)\), the vertex group
\(H=\langle a,b^{-1}ab\rangle\), and the shear
\(\tau(a)=a,\ \tau(b)=a^{-1}b\). Write
\(\delta(w)=w\tau(w)^{-1}\). The shear fixes both vertex
generators. For a positive stable letter the difference is \(a\),
and for a negative stable letter it is \((b^{-1}ab)^{-1}\).

## Checked Britton reduction and path recurrence

In a reduced HNN word, cancel the last stable letter against its
sheared inverse. If there is a penultimate stable letter, the next
pinch would require a vertex conjugate of one of the two remaining
generators or its inverse to lie in the relevant cyclic subgroup.
The two vertex abelianization coordinates exclude the wrong cyclic
subgroup. In the correct subgroup, the centralizer of a free
generator forces the same pinch in the original word. Britton's
lemma now gives
\[
 \delta(w)\in H \quad\Longleftrightarrow\quad
 \text{the reduced HNN expression of }w\text{ has at most one stable letter}.
\]
The zero-letter case gives \(\delta=1\), and the one-letter case
gives a conjugate of a nonidentity vertex generator or inverse.
Thus \(\operatorname{Fix}(\tau)=H\).

The checked third-pairing candidate is trivial precisely when
\(\delta(wb)\in H\). In the original frame the pairing identity is
\(P_1(wb)=tP_3(w)\). Combining these two statements with
`SingleEntry.faithful_iff_third_pairing` gives
`FoldingHNN.faithful_iff_long_path_pairing`. The remaining condition
is nonzero first-axis pairing for every reduced HNN path with at
least two stable letters. [Lean Britton reduction](../Proofs/OuterPairingHNN.lean)

In the normalized lattice the form is
\(J=\operatorname{diag}(1,1,s)\), where \(s=t+t^{-1}\).
The original first pairing is \(-(1+t)\) times the normalized
first diagonal entry. Consecutive columns of the path are norm-one
and orthogonal. After an initial integral edge frame, the coordinates
\((d_i,q_i)\) of the new axis in the first and third frame
directions satisfy \(N(d_i)+sN(q_i)=1\), where
\(N(f)=f\bar f\). A frame update is
\[
 T(d,q)=\begin{pmatrix}0&d&-s\bar q\\1&0&0\\0&q&\bar d\end{pmatrix}.
\]
Its determinant is \(-1\). If \((x,y,s z)\) is the row of
pairings with the root axis, multiplication by \(T(d,q)\) gives
the recurrence
\[
 (x,y,z)\longmapsto(y,xd+szq,-x\bar q+z\bar d).
\]
Lean constructs these turns for an arbitrary nonempty reduced word.
It also proves that the endpoint pairing of an even path is
nonzero by reducing at \(t=1\) in characteristic two. The reduction
kills \(s\), so the two axial pairings alternate between zero and a
unit. [Frame and recurrence](../Proofs/OrthogonalPath.lean)

## Signed height and the first six-edge obstruction

In the normalized frame let \(n(w)\) be the signed exponent of
\(b\). At \(t=-1\) the first column of \(w\) is
\((1-n^2,2n-n^2,n^2-n)^{\mathsf T}\). The pairing of columns at
heights \(h,k\) evaluates to \(1-(k-h)^2\). In particular,
any vanishing first pairing has height difference \(\pm1\).
These formulas and the resulting restriction on the values of
\(q\) below have Lean proofs. [Signed height check](../Proofs/OrbitTurnHeight.lean)

Here is a paper strengthening of the low-span bound for a
six-edge cycle of actual orbit axes. For each edge the height
changes by one. For the closing pair of an orthogonal five-edge
path this follows from the preceding specialization. Heights
are also well defined on projective orbit lines. Two norm-one
representatives of the same line differ by a unit of norm one, and
the pairing formula at \(-1\) implies that their height difference
\(m\) satisfies \((1-m^2)^2=1\), hence \(m=0\).

Call a turn a reversal when the two adjacent height steps have
opposite signs, and a continuation otherwise. The diagonal turn
coordinate is the pairing of the two outside axes, so its value
at \(t=-1\) is \(1\) at a reversal and \(-3\) at a
continuation. The norm equation with \(s=-2\) gives
\(q(-1)=0\) at a reversal and \(q(-1)=\pm2\) at a
continuation. Unit changes of the frame preserve these absolute
values.

At a primitive sixth root \(\zeta\) the form specializes to the
identity. The folded matrix of \(a\) is diagonal and that of
\(b\) is monomial with coordinate permutation \((0\ 1\ 2)\).
Thus the axes at heights \(h\) occupy coordinates \(h\bmod3\).
A reversal has \(q(\zeta)=0\) and \(d(\zeta)\ne0\). A
continuation has \(|q(\zeta)|=1\) and \(d(\zeta)=0\).
At \(t=1\) positivity gives \(q(1)=0\) in every turn.

### Allowed small spans

Write \(Q=1-t\), \(p=t+t^{-1}-1\), and
\(\phi=t^2-t+1=tp\). A reversal's nonzero transverse coordinate
is divisible by \((t-1)(t+1)\phi\), so has span at least four.
A span-three coordinate is associated to \(2pQ\) by the earlier
norm classification. Its value at \(-1\) has absolute value
12. Span two is already excluded by the norm equation. Thus a
continuation either has span one or has span at least four.
[Small-turn classification](fold-low-span-cycles.md)

A continuation of span four would have \(q\sim Qr\) with
\(r=(a+bt)\phi+A+Bt\), \(b(a+A)\ne0\). At the sixth root
the norm of \(A+B\zeta\) is one, so \(A^2+AB+B^2=1\).
Up to overall sign, \((A,B)=(1,0),(0,1),(1,-1)\).
At the negative unit, \(|3(a-b)+A-B|=1\), forcing
\(a-b=0,0,-1\), respectively.

For unit-circle values with \(s=1/2,3/2\), the norm equation
gives \(N(r)\le4/3\). At these two values the sum of the
norms of \(r\) is
\[
 2+\tfrac12(a^2+b^2+ab+aA+bB+2bA).
\]
Indeed \(\phi=tp\), so the cross term in \(N(r)\) is
\(p((aA+bB)s+2aB+bA(s^2-2))\). Adding the two bounds forces the
integer in parentheses to be at most one. In the three cases it
is \(3b^2+3b,\ 3b^2+b,\ 3b^2-b\), respectively. The only
allowed integers have \(b=0\) or have \(b=-1,a+A=0\) in
the first case. This contradicts the span-four assumption. Every
nonminimal continuation therefore has span at least five.

### Total span at least twenty

The earlier closing equation requires at least two nonminimal
turns in each window of four. If exactly three turns are nonminimal,
they alternate. The six-cycle has three steps of each sign.
With two reversals, their positions are opposite and hence cannot
both lie among three alternating turns. At least four turns are
nonminimal, giving span at least \(2\cdot4+2\cdot5+2=20\).
Six reversals give span at least 24.

With four reversals, a total below 20 would force both continuations
to have span one and every reversal to have span at most five.
At the two continuations the cyclic sign runs have length two,
one positive and one negative. These runs are adjacent among the
four alternating runs, so a window reads continuation, reversal,
continuation, reversal. At \(\phi\), the respective valuations
of \((d,q)\) are \((1,0),(0,1),(1,0),(0,1)\). For a reversal
of span at most five, the order of \(q\) at \(\phi\) is one
because \((t-1)(t+1)\phi^2\) has degree six. The conjugation
\(t\mapsto t^{-1}\) preserves this valuation. In the ordering
of the earlier three-term closing equation the term valuations
are \(1,2,2\), which makes cancellation impossible. This proves
the bound for the actual six-edge cycle, and for a five-edge
path closed by an additional orthogonal pair. The span argument
uses paper deductions from the earlier small-turn classification.

## Exact failure of two last-turn screens

In a closing turn with input ((x,y,z)), the quotient test is
exact. If (xd+szq=0) and (r=-xar q+zar d), then
[
 x=-sq r,qquad z=d r.
]
The converse follows by substitution. The forward implication
uses (N(d)+sN(q)=1) and is certified by
`OrthogonalPath.closing_turn_coordinates`.

The simpler condition that the two divisions exist separately
cannot decide closure. The reduced five-edge path
(b a^{-2}b^{-1}c^{-2}b a^{-2}b^{-1}c^2 b), with
(c=b^{-1}ab), passes both divisions and has unequal quotients.
The exact replay checks the two quotients in integral edge
frames and finds a nonzero pairing.

A signed extreme-coefficient argument likewise needs more than
the first coefficient at each end. The reduced seven-edge
word (b^{-3}c^{-1}b^2c b^2) has signed stable exponent one.
In the last turn, both (xd) and (szq) run from degree (-5)
to degree (8), with coefficients (-1,-1) and (1,1) at the
two common extremes, respectively. Both ends cancel and the
output has twelve terms supported in degrees (-4) through
(7). The replay verifies these terms and agrees with direct
normalized Laurent matrix multiplication.

## Verification and remaining condition

```sh
lake build Proofs.OrbitTurnHeight
(ulimit -s unlimited && lake env leanchecker Proofs.OrbitTurnHeight)
python3 -B notes/fold-third-pairing-path.py
python3 -B notes/fold-outer-pairing-hnn.py
python3 -B notes/fold-hnn-orbit.py
python3 -B notes/fold-low-span-cycles.py
```

The checked criteria and turn-height statements use only
`propext`, `Classical.choice`, and `Quot.sound`.
The HNN and pairing replay checked 236,194 classifications through
free length ten and compared Laurent pairings through length seven.
The frame replay checks both previously known degree cancellations,
the width reversal, and the formal norm-one hexagons. The
low-span replay checks the small-turn classification and the
three-term valuations. The remaining condition in
`faithful_iff_long_path_pairing` is the nonzero endpoint at all odd
lengths of at least five. The two-place width data alone do
not provide that induction.
