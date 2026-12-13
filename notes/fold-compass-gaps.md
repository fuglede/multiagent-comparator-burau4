# Separating a word at a long run

Use the [binary matrices](fold-compass.md) and write \(B_r\) for the
product of the letters in \(r\). All the results below are Lean proofs
in `Burau4.Compass`. Import `Proofs.CompassStrata`.

## A rank-one term with a controlled error

Put
\[
  v=(1,-X,X)^t,\qquad w=(1,1,X),\qquad
  U=vw,\qquad D=wv=1-X+X^2.
\]
Then \(PU=UP=-U\) and \(U^2=DU\). The flag \(a=0\) selects
\(E_0=U\) and \(a=1\) selects \(E_1=I\). Use
\[
  b_{ab}(r)=(E_a B_r E_b)_{00},\qquad
  L(r)=b_{00}(r)=wB_rv,\qquad \ell(r)=\operatorname{ord}_X L(r).
\]
In Lean these are `bridge`, `link` and `low false false`. The ordinary
corner is \(b_{11}\). Whenever at least one endpoint uses \(U\), the
[entry is nonzero](../Proofs/CompassBridge.lean). At \(X=-1\) the
steps are signed permutations, and the entry is a sign or a sum of
three signs.

If \(X\) divides the second coordinate of a column \(z\), then
\[
  DP^n z \equiv (-1)^n Uz \pmod {X^n}.
\]
Indeed \(Dz-Uz=(a,b,c)^t\) satisfies \(a+b+Xc=0\) and \(X\mid b\).
The action of \(P\) gives \((X^2c,Xa,b)^t\). Dividing by \(X\)
restores both conditions. This is
[`divided_error`](../Proofs/CompassProjection.lean).

Suppose all three entries of row zero of \(E_aB_l\) are divisible
by \(X^d\), always true with \(d=0\). Then
[`Row.compare_gap`](../Proofs/CompassPropagate.lean) gives
\[
 D b_{ab}(lP^n r) \equiv
 (-1)^n b_{a0}(l)b_{0b}(r) \pmod {X^{d+n}}.
\]
Consequently, if \(d+n\) exceeds the sum of the two orders on the
right, the left entry is nonzero with exactly that order. This uses
\(D(0)=1\). See [`Row.gap_long`](../Proofs/CompassGap.lean).

## Finiteness for arbitrary corner zeros

Let \(q\) count the Q's, \(k=q+a+b\) and \(C(k)=2\cdot3^k-1\).
[`low_cap` and `minority_cap`](../Proofs/CompassMinority.lean) give
\[
  \operatorname{ord}_X b_{ab}(r)\le C(k)\quad(b_{ab}(r)\ne0),
  \qquad
  b_{11}(r)=0\ \Longrightarrow\ |r|+2\le C(m+2)
\]
where \(m=\min(\#P,\#Q)\).
Thus [`finite_corners`](../Proofs/CompassFinite.lean) proves finiteness
at any bounded minority count. There is a much smaller
[quadratic bound for square words](fold-compass-symmetry.md).

The proof inducts on word length. With a projected endpoint we may
strip adjacent P's there, changing only a sign. After trimming, any
positive P gap splits \(k\) into positive parts \(i,k-i\), counting
one virtual Q at each unprojected end. If the gap exceeds
\(C(i)+C(k-i)\), the previous test proves nonvanishing and bounds
the order by \(C(k)\). Otherwise [summing the bounds](../Proofs/CompassGapSum.lean)
over the possible positions, adding the Q's and allowing two degrees
for the endpoints, gives \(|r|+2\le C(k)\) for \(k>0\). This also
bounds the degree of the entry. A trimmed word of cost zero is empty.
For a corner zero the long gap alternative is impossible. Flipping
the two letters yields the claimed minimum.

## Consecutive gaps need only local comparisons

For a prefix \(l\), a margin \(i\) means that
\(\operatorname{ord}_X b_{a0}(l)\le d+i\) for some common row order
\(d\). On appending \(P^n r\) with \(r\ne\emptyset\) and
\(n>i+\ell(r)\), the order of the projected entry increases by
exactly \(\ell(r)\). Every new row entry inherits at least the old
projected order by `Row.propagate`. The new margin is therefore
\(\ell(r)\), independently of the length of the prefix.

[`Flow`](../Proofs/CompassFlow.lean) composes these transitions. If a
word \(s\) takes margin \(i\) to \(j\le i\), it cannot satisfy
`Square`. Passing twice from the empty prefix gives
\(\ell(ss)\le\#P(s)\), whereas \(B_s^2=X^{2h}I\) would give
\(\ell(ss)=2h>\#P(s)\). See [`Flow.no_square`](../Proofs/CompassFlowCycle.lean).
In particular, for a cyclic list of pieces \(P^{n_i}r_i\) it suffices
that \(n_i>\ell(r_{i-1})+\ell(r_i)\) at every gap.

For all \(a,n,b\ge0\),
[`low_one_run` and `low_two_runs`](../Proofs/CompassTwoRuns.lean) show
\[
  \ell(Q^a)\le1,\qquad \ell(Q^aP^nQ^b)\le2.
\]
At \(X=2\) modulo 8, \(wQ^a\) stays in a [six-element set](../Proofs/CompassEight.lean)
and \(Q^bv\) in a four-element set. Checking the resulting scalar
products for \(n=0,1,2\) excludes divisibility by \(X^3\).
For \(n\ge3\) the comparison at the middle gap suffices.

It follows that any concatenation of
\(P^{5+k}Q^{1+a}P^nQ^{1+b}\), with independent nonnegative parameters
in every piece, fails `Square`. Appending a terminal \(P^{3+j}\)
also guarantees a nonzero ordinary corner for \(j\ge0\). See
[`no_separated` and `corner_separated`](../Proofs/CompassSeparated.lean).
