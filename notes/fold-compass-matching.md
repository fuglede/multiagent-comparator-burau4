# Three variable blocks in a line return

Import [`Proofs.CompassMatchCriteria`](../Proofs/CompassMatchCriteria.lean)
and open `Burau4.Compass.Match`. Use the [binary matrices](fold-compass.md)
\(P,Q\), with \(B_w\) their product in word order. The two seed columns are
\(v_P=(1,-X,X)^t\) and \(v_Q=(X,1,-1)^t\). Write \(w:d\to e\)
if \(B_w v_d\) lies on the \(v_e\) line. A return means \(w:P\to P\).
The [line criterion](fold-compass-line.md) equates failure of faithfulness
with the existence of a return containing Q.

## Results

For **any three disjoint constant blocks** in a minimal return,
let \(A,B,C\) be their lengths and \(n\) the number of other letters.
Minimality means no shorter return containing Q weakly decreases both
letter counts. The blocks can have any letters and need not be maximal.
[`triple_min` and `triple_sum`](../Proofs/CompassMatchTriple.lean) prove
\[
  \min(A,B,C)\le n+34,\qquad A+B+C\le 7n+168.
\]
The first constant drops to 26 for multiples of three and 14 for
multiples of six. In the [sixth-root criterion](fold-compass-cusp.md),
a nonempty selection of \(r\) blocks of lengths divisible by three
all at least \(n+2r+21\) thus needs **at least four blocks**.
See [`four`](../Proofs/CompassMatchFour.lean). The previous argument
allowed an alternating triple.

Two further results apply **without minimality**. Fix an alternating
pattern \(d,g,d\) with \(d\ne g\), words \(u,v,w,z\), and
\(n=|u|+|v|+|w|+|z|\). Put
\[
       F(a,b,c)=u\,d^{6a}\,v\,g^{6b}\,w\,d^{6c}\,z .
\]
Fixed residues can be included in the words between the variable
blocks. The exponents \(a,b,c\) and all increments are natural numbers
including zero.

* If \(F(a,b,c)\) returns and \(\min(6a,6b,6c)>n+14\), then
  \(z:P\to d\) or \(w:d\to g\).
  See [`Frame.long_transport`](../Proofs/CompassMatchLong.lean).
* For the family \(F(a+k,b+k,c+k)\), either at most two values
  of \(k\) give returns, or every value does. **Every value works
  exactly when the initial word returns and at least one row of this
  table holds in full.**

| | First required transport | Second required transport |
|---|---|---|
| Left pair of blocks cancels | \(v:g\to d\) | \(z:P\to d\) |
| Right pair of blocks cancels | \(w:d\to g\) | \(u:d\to P\) |

See [`Frame.classify` and `Frame.all_iff`](../Proofs/CompassMatchClassification.lean).
If neither row holds and \(i<j\) both give returns, then
[`Frame.two_bounds`](../Proofs/CompassMatchTwo.lean) gives
\[
       6(a+b+i+j)\le n+14,\qquad 6(b+c+i+j)\le n+14.
\]
These are necessary conditions. No example with exactly two returns
is asserted.

## Cutting at the middle block

Let \(D=1-X+X^2\), \(L_d=v_d r_d\), where \(r_P=(1,1,X)\)
and \(r_Q=(X,1,X)\), and let \(H_d=DI-L_d\).
Write \(E_d^1=L_d,\ E_d^0=H_d\), identifying P with 1 and Q with 0.
The two projectors are scaled by \(D\). Their
[power formulas](../Proofs/CompassMatchParts.lean) are
\[
 D B_{d^{6k}}= E_d^d + X^{6k} E_d^{1-d},
 \qquad E_g^e B_{g^{6b}}=X^{[e\ne g]6b}E_g^e.
\]
Set \(U_r=X^{|r|+1}B_r^{-1}\). In the coordinates
\((x,y,Xz)\) both inverse steps after multiplying by \(X\) have
degree at most one. Clearing the change of coordinates gives
[`pull_bound`](../Proofs/CompassMatchInverse.lean), an entry degree
bound of \(|r|+2\) for \(U_r\).

Define four fixed columns
\[
 R_j=B_w E_d^j B_zv_P,\qquad S_j=U_v E_d^j U_uv_P .
\]
Set \(s=|u|+|v|+2+6a\). A return has multiplier
\(\epsilon X^m\) with \(\epsilon=(-1)^{|F|}\) by the
[phase theorem](fold-compass-returns.md). Pull back the left part
and project onto each middle eigenspace. The
[cut equations](../Proofs/CompassMatchCut.lean) become
\[
 X^{s+[e\ne g]6b}E_g^e(R_d+X^{6c}R_g)
 =\epsilon X^m E_g^e(S_g+X^{6a}S_d), \qquad e=0,1 .
\]
The four right columns after projection have degrees at most
\(r=|w|+|z|+5\), and the four left ones at most
\(l=|u|+|v|+9\). Thus \(r+l=n+14\).

Call the frame live if \(H_g R_0,H_g R_1\) are both nonzero.
If the former vanishes, [`miss_line`](../Proofs/CompassCuspPull.lean)
forces \(H_d B_zv_P=0\). If the latter vanishes,
\(H_g B_w v_d=0\) since \(r_d B_zv_P\ne0\).
Either case yields the required transport. A minimal return with
\(b,c>0\) is [live](../Proofs/CompassMatchActive.lean). Otherwise we
could drop the last block or erase a triple from each of the last
two blocks.

In a live frame with all three lengths greater than \(r+l\),
the two occupied degree intervals of the \(R\) terms in the plane
equation must hit different intervals of the \(S\) terms. The gaps force
[separate equality of the two terms](../Proofs/CompassMatchBands.lean).
The line equation shifts the \(R\) intervals relative to the \(S\)
ones by \(6b\) in one direction or the other. The two extreme terms
are now isolated. They must vanish, giving
\[
                   L_gR_0=L_g S_0=0.                       \tag{1}
\]
One consequence is that the equations survive removing six letters
from each block, up to a common power of \(X\).
[`contract`](../Proofs/CompassMatchRebuild.lean) uses this to shorten
a minimal return. The [two changes of direction](fold-compass-cusp.md)
handle the nonalternating triples. For general lengths, place each
remainder modulo six among the fixed letters. The exterior length
increases by at most 15 and the shortest block loses at most five.
The sum bound follows by treating the shortest block as fixed in
the previous two-block sum inequality.

## Why the separated identities force transport

Use \(p^*=p(X^{-1})\), \([p]=pp^*\), and \(\Delta=[D]\).
The [invariant Laurent norm](../Proofs/CompassMatchNorm.lean) \(N\)
is unchanged by every \(B_r,U_r\), and \(N(v_P)=N(v_Q)=h\ne0\).
[Orthogonality](../Proofs/CompassMatchOrthogonal.lean) gives
\[
                 N(H_d A)=\Delta N(A)-[r_d A]h.
\]
The separated plane identities imply \(N(H_g R_j)=N(H_g S_{1-j})\)
because the omitted signs and powers of \(X\) have norm one.
Put
\[
 x=[r_d B_zv_P],\quad y=[r_d U_uv_P],\quad
 p=[r_g B_wv_d],\quad q=[r_g U_vv_d].
\]
Under (1), the right norms for \(j=1,0\) are respectively
\(x(\Delta-p)h,\ \Delta(\Delta-x)h\), with the corresponding
expressions using \(y,q\) on the left. Matching them in reverse
order gives the [balance equations](../Proofs/CompassMatchCells.lean)
\[
                 xp=yq=\Delta(x+y-\Delta).                 \tag{2}
\]

All four quantities are symmetric integral Laurent polynomials
with values 1 at \(X=1,i\) and either 1 or 9 at \(X=-1\).
At \(-1\) the steps act by signed permutations. At \(i\) the
seed lines agree and the steps act on this line by signed monomials.
See [`path_good` and `pull_good`](../Proofs/CompassMatchGood.lean).
These three values [determine any such polynomial of radius at most
two](../Proofs/CompassMatchInterpolate.lean), giving exactly
\(1\) or \(\Delta\). Here radius is the largest absolute exponent.

[`balance`](../Proofs/CompassMatchBalance.lean) proves that (2) forces
\(x=\Delta\) or \(y=\Delta\). Indeed, suppose neither holds.
Then neither \(p\) nor \(q\) equals \(\Delta\). If \(x,y\) both have
radius at most two they are both 1, impossible at \(-1\). Otherwise
take \(x\) of maximal radius among \(x,y\). Comparing highest powers
in (2) gives radius at most two for \(p\), so \(p=1\). A strictly
smaller radius for \(y\) then makes the right side have radius two
higher than the left. Equal radii force \(q=1\), hence \(x=y\),
again impossible at \(-1\).

By anisotropy, either conclusion contradicts liveness. More precisely,
\(x=\Delta\) forces \(q=\Delta\), yielding the first row of the table.
Similarly \(y=\Delta\) forces \(p=\Delta\), yielding the second.
The conversions are [`sends_iff`, `off_iff` and `sends_pull`](../Proofs/CompassMatchPairing.lean).

## Three samples suffice

Under a common increment \(k\), the sign stays fixed and the
[moment scan](../Proofs/CompassMatchGrowth.lean) increases the phase
exponent by \(6k\) for \(g=Q\) and \(12k\) for \(g=P\).
Put \(T=X^{6k}\). Removing common powers, the plane equation has
the form \(A+TB=C+TD\). The line equation has the form
\(T(A'+TB')=C'+TD'\) or its left-right exchange.
All coefficients here are fixed columns, including the original
shifts and signs. [Three samples](../Proofs/CompassMatchThree.lean)
force polynomial identities in \(T\). The constant and quadratic
terms of the line equation give (1), and the plane coefficients give
the reversed norm identities. This proves necessity of the table.
Conversely a transport intertwines the scaled projectors, so paired
increments [cancel](../Proofs/CompassMatchCancel.lean) up to a
monomial.

For two samples, absorb the smaller increment \(i\) in the initial
lengths. The plane coefficients still match. Write \(T=X^{6(j-i)}\)
for the remaining increment. The two line equations at 1 and \(T\)
give \(TB'=-C'\). If these columns vanish the table applies. Otherwise
the frame is live, and comparing the support intervals in this
identity with the two matched plane intervals gives both bounds
above. See [`axis_limit`](../Proofs/CompassMatchExtent.lean).

## Verification and scope

[`faithful_iff_lines`](../Proofs/CompassMatchCriteria.lean) combines
the new conditions with the earlier line tests. It still quantifies
over unbounded Q counts. In particular these arguments leave single
isolated returns with no long triple unresolved.
The [pivot move](fold-compass-pivot.md) adds restrictions from
changing the path, including changes that alter both letter counts.

Each new module passed an individual Lean 4.36.0 check and a focused
`leanchecker -v` replay. Axiom audits of `Frame.classify`,
`Frame.all_iff`, `Frame.two_bounds`, `Frame.long_transport`, `balance`,
`triple_min`, `triple_sum`, `four` and `faithful_iff_lines` reported only
`propext`, `Classical.choice` and `Quot.sound`. Neither alternative
in `Challenge.lean` has been discharged.
