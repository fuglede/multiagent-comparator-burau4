# Signed integer walks and the second derivative

**Lean-verified partial result.** Import `Proofs.CompassSignalCriterion`
and open `Burau4.Compass.Signal`. The previous
[seven-turn argument](fold-compass-seven.md) studied positive products
of singleton turns. Here inverse turns are allowed. In particular
the following criterion covers the **entire** kernel.

* [`faithful_iff_candidates`](../Proofs/CompassSignalCriterion.lean)
  reduces faithfulness to excluding the identity matrix for every
  nonempty, freely reduced signed walk satisfying the tests below.
  `kernel_candidate` encodes each nonidentity kernel braid.
  `candidate_braid` gives a specific nonidentity kernel braid from
  a successful walk.
* [`survives`](../Proofs/CompassSignalAlignment.lean) excludes a
  family at arbitrary length. Choose either direction of travel.
  If the transformed labels in that direction are given by a
  rounded quadratic with periodic corrections as described below,
  the matrix cannot be the identity. Labels in the opposite direction
  need not obey a rounding rule.
* For **positive** products on the integers, every fiber is
  [finite](../Proofs/CompassSignalStairs.lean). A Euclidean squared
  norm and six linear readings of the transformed labels are
  determined by the matrix. [`positive_rigid`](../Proofs/CompassSignalProfile.lean)
  also gives a direct uniqueness test on the positive two-letter
  words in the [excursion problem](fold-compass-heights.md).

There is no bound on the length or on the size of the integers.
We do not know how to exclude all remaining candidates.

## The free group on integer labels

Write \(a,b\) for the folding generators. Let
\(u_i=a^i b^{-1}a^i\) for \(i\in\mathbb Z\).
[`embed_injective`](../Proofs/CompassSignalEmbed.lean) proves that
these elements freely generate a subgroup. Act on pairs
\((k,x)\in\mathbb Z\times F(\mathbb Z)\) by
\[
 a(k,x)=(k+1,x),\qquad b^{-1}(k,x)=(-k,[k]x)
\]
where \([k]\) is a free generator. Then \(u_i(0,x)=(0,[i]x)\),
so the action on the slice \(k=0\) decodes all products of the \(u_i\).

Every folding word has form \(w(u_i)a^j\), by pushing powers of \(a\)
to the right. In the normalized frame \(u_i\) has matrix \(E_i S\),
with \(E_i\) a conjugated reflection and \(S\) the swap. Each factor
and its inverse obey the [drift test](../Proofs/TurnDrift.lean).
Thus an identity matrix forces \(j=0\).
[`from_kernel`](../Proofs/CompassSignalKernel.lean) proves that
each kernel braid is the image of a unique element of \(F(\mathbb Z)\).

Substitute \(t=-z\) and put \(P=1+z+z^{-1},\ J=1-P^2\).
In the [new frame](../Proofs/CompassSignalFrame.lean) a positive
step is the matrix
\[
 V_i=\begin{pmatrix}0&1&0\\-P&0&Jz^i\\z^{-i}&0&P\end{pmatrix},
 \qquad
 V_i^{-1}=\begin{pmatrix}0&-P&Jz^i\\1&0&0\\0&z^{-i}&P\end{pmatrix}.
\]
The two products intertwine by \(\operatorname{diag}(1,1,1+z)\).
Left and right multiplication by this diagonal matrix are injective
over the Laurent ring. The substitution is involutive. Thus `run_eq`
is an equivalence even over the integral ring.

## Height, linear constraints and energy

For a walk \((i_j,\epsilon_j)\), \(\epsilon_j=\pm1\), multiply
the \(V_{i_j}^{\epsilon_j}\) in written order. Start at height zero
and move by \(\epsilon_j\). Write \(h_j\) for the **lower endpoint**
of the edge of step \(j\). Set
\[
 n=\sum_j\epsilon_j,\qquad
 L(Y)=\sum_j \epsilon_j i_j Y^{h_j},\qquad
 s_j=\epsilon_j i_j+2\sum_{k>j}\epsilon_k i_k,\qquad
 E=\sum_j\epsilon_j s_j^2.
\]
Equality of matrices implies equality of \(n\), of \(E\), and of
\(L\) modulo
\[
 M(Y)=(Y-1)^4(Y^2+Y+1)
     =1-3Y+3Y^2-2Y^3+3Y^4-3Y^5+Y^6 .
\]
This explains the seven coefficients found in `Seven.Reads.line`.
Here \(Y\) is a formal variable recording the height, separate
from the matrix parameter \(z\).

For an integer-only test, scan the word **from right to left**,
starting with \(n=E=0\) and six zero counters \((a,b,c,d,x,y)\).
Prepending a positive step of label \(i\) adds one to \(n\), adds
\((i+2a)^2\) to \(E\), and replaces the counters by
\[
 (i+a,\ a+b,\ b+c,\ c+d,\ y,\ i-x-y).
\]
For a negative step subtract one from \(n\), subtract \((-i+2a)^2\)
from \(E\), and use the inverse counter update
\[
 (a-i,\ b-a+i,\ c-b+a-i,\ d-c+b-a+i,\ i-x-y,\ x).
\]
An identity needs all eight integers to vanish.

[`count_iff`](../Proofs/CompassSignalExact.lean) proves the six
counters agree **if and only if** the polynomial difference is a
multiple of \(M\). With \(u=Y-1\), the two remainders are
\(a+bu+cu^2+du^3\) modulo \(u^4\) and \(x+y+xY\) modulo \(Y^2+Y+1\).
The factors need care over the integers. To combine divisibility,
one can remove a factor \(Y-1\) at a time by evaluation at \(1\),
where the other factor evaluates to \(3\).
[`remove_cyclo`](../Proofs/CompassSignalDivisor.lean) proves this
without a rational change of coefficients.

## How the matrix determines the integers

Use the coefficient moments \(\mu_k(\sum f_j z^j)=\sum f_j j^k\).
They implement the derivatives at zero after putting \(z=\exp(t)\).
Write \(W\) for the matrix of the walk.

1. At \(z=1\) every positive step has the same value \(C=V_0(1)\).
   Acting on \((-1,1,0)^t\), \(\mu_0 W=C^n\) gives
   \((-1+2n,1+2n,-n)^t\). This recovers \(n\).
2. The [first derivative](../Proofs/CompassSignalSlope.lean) is
   \(\mu_1 W=(aH_0+bH_1+cH_2+dH_3)\mu_0 W\), where
   \[
     H_0=(\mu_1 V_1)C^{-1},\qquad H_{r+1}=CH_r C^{-1}-H_r.
   \]
   Direct matrix equalities give \(H_4=0\) and independence of the
   first four matrices. The product rule gives the counter update.
3. Modulo \(P\) a step cyclically permutes the coordinates with
   monomial weights. In each row \(r\), the entry in column \(r+n\)
   modulo three equals \(z^e\) modulo \(P^2\), with exponents
   \(e=x,y,-x-y\) in order. All other entries are multiples of \(P\).
   The [row induction](../Proofs/CompassSignalRows.lean) and
   [cube-root derivative](../Proofs/CubeRoot.lean) recover both
   integers exactly.
4. For the [second derivative](../Proofs/CompassSignalEnergy.lean)
   take \(r=(2,2,-1)^t\), fixed by \(C\).
   Write \((U,V,Z)^t=\mu_2(Wr)\). Then
   \[
   U+V+4Z=16a^2,\qquad
   U+2Z=-8a^2-32ab+12E-4n.
   \]
   Indeed \(\mu_1(Wr)=(8b,8a+8b,-2a-4b)^t\).
   If \(T=U+V+4Z,\ B=U+2Z\), prepending \(V_i\) gives
   \(T'=T+16i^2+32ia\) and \(B'=B+T+4i^2-4-32ib\).
   Substitution proves the displayed identities by induction. The
   step is reversible, so the identities also cover negative steps.

## Rounding in one direction

Let \(D>0\) be an integer. With integral parameters take
\[
 g(h)=u+vh+w\binom h2+\alpha(-1)^h+e_{h\bmod3},
 \qquad (e_0,e_1,e_2)=(p,q,-p-q).
\]
The curve is implemented by advancing its six coefficients with
`Curve.next` or `Curve.prev`. Let \(c(h)\) be the nearest integer to
\(g(h)/D\), rounding a tie upwards. The exact rule is
\(\lfloor(2g(h)+D)/(2D)\rfloor\).

The theorem `survives` applies if \(s_j=c(h_j)\) for every upward
step, or if it holds for every downward step. The proof uses
\[
 R_h(s)=3\bigl(4D s^2-2(4g(h)+1)s\bigr).
\]
The small linear correction gives a **unique** integral minimizer
\(c(h)\), including at ties. The six counters compute
\(3\sum_j\epsilon_j s_j g(h_j)\) by the linear functional
[`evaluate`](../Proofs/CompassSignalCurve.lean). More explicitly,
`bill_up` and `bill_down` in
[CompassSignalPotential](../Proofs/CompassSignalPotential.lean)
give the signed sum of the \(R_{h_j}(s_j)\) from the six counters
and \(E\). This sum vanishes for an identity.

On a closed walk each edge is crossed equally often in both directions,
so the signed sum of the minima vanishes as well. If the upward
steps all realize their minima, the downward steps must too.
The same reasoning works with the signs reversed. At any reversal
of direction the two steps now have the same \(s_j\), which forces
the original labels \(i_j\) to be equal. They would freely cancel.
A nonempty reduced walk of height sum zero must change direction,
a contradiction.

## Positive words

For \(p=(i_0,\ldots,i_{n-1})\) with all signs positive, put
\(S_p(Y)=\sum s_j Y^j\), with \(s_j=i_j+2\sum_{k>j}i_k\).
The transform `stairs` is invertible by solving from the right.
The squared norm of this vector is \(E\), so any other positive
labeling of the same matrix must lie on the same integer sphere of
the same dimension. This gives `finite_fiber`.

[`stats_iff`](../Proofs/CompassSignalFactors.lean) identifies equality
of the six counters with
\[
 (Y-1)(Y^2-1)(Y^3-1)\mid S_p(Y)-S_q(Y).
\]
Indeed \((Y-1)S_p=(Y+1)L_p-2L_p(1)\), and evaluating this relation
at \(-1\) recovers \(L_p(1)\) from \(S_p(-1)\).
[`pathM_rigid`](../Proofs/CompassSignalRounding.lean) proves uniqueness
whenever the stair sequence is obtained by rounding the curve above.

In a word over \(b,a^{-1}\), record the number of \(a^{-1}\) letters
strictly to the right of each \(b\), in order. This list is `profile`.
Under the [seven-turn encoding](fold-compass-seven.md) the stairs
are the profile minus a common offset. Thus if the profile is
obtained by rounding such a curve, **no other positive word has
the same matrix**. For example, this works when those counts are
\(m(n-1-j)\) for \(0\le j<n\) and any \(m\ge0\), and also when
they are \(\lfloor (n-1-j)^2/5+1/2\rfloor\).
The roles of the letters can be exchanged by `Seven.flip_positive`.

## Verification and scope

The 21 `CompassSignal…` modules passed individual Lean checks and
individual `leanchecker` replays. The axiom audits for the kernel
correspondence, divisibility equivalences, energy, positive
rigidity, signed obstruction and final criteria reported only
`propext`, `Classical.choice` and `Quot.sound`. No enumeration of
words was used. The tests are necessary conditions. Establishing
that no surviving candidate has matrix one, or finding such a
candidate, remains open in this work.
