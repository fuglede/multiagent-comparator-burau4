# Recovering missing powers and testing the intervening subgroup

**Lean-verified partial results.** Import
[`Proofs.CompassPoleSuffix`](../Proofs/CompassPoleSuffix.lean) and open
`Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole`.
The end results are `exterior_pair`, `repair_eq`, `filling_matrices`,
`faithful_iff_seed` and `unfaithful_iff_seed`. The reductions leave an
unbounded word problem. Neither alternative of `Challenge.lean` is proved.

The [nearest-level argument](fold-compass-flank.md) strengthens this
to exact cancellation across an arbitrary middle word when either
outside label is −1 or 2. It also gives a fixed equation on negative labels.

Use the [single-equation reduction](fold-compass-incidence.md).
In the free group on \(a,b\), put \(G_i(k)=b^{-i}a^k b^i\) and
\(H=\langle G_0(1),G_1(1)\rangle\). Call a label *outside* if
\(i\notin\{0,1\}\). For a product \(x\), acceptance means that
some \(h\in H\) makes the sum of entries 10 and 20 of \(X(hx)\)
zero. Here \(X\) uses \(t=-z\) and indices start at zero. Acceptance
is unchanged by multiplying on either end by elements of \(H\).
Any accepted \(x\notin H\) yields a nonidentity braid in the kernel.

## Two outside powers with an arbitrary middle word

Suppose \(u\in H\) and \(G_i(k)uG_j(l)\) is accepted. Use the
nonnegative remainder convention for signed integers. If
\[
             i\bmod 6 \in \{2,3,4,5\},\qquad 6\nmid k,
\]
then [`exterior_pair`](../Proofs/CompassPoleExterior.lean) proves
\[
     j=i,\quad l=-k,\quad X(u)_{00}=z^{-M},\quad
     M\equiv0\bmod2,\quad \zeta^M X(u)(\zeta)=I
\]
for a primitive sixth root \(\zeta\). This forces the **whole**
specialized matrix of the middle word. In particular any middle
word failing the scalar condition excludes every possible second power.
There is no bound on its length. Specialization loses information.
For example \(G_0(6)\) passes the scalar condition.

Without any residue condition, if both labels are outside and \(k\ne0\),
their distances \(\max(-i,i-1)\) from the central pair differ by
at most one ([`adjacent_depths`](../Proofs/CompassPoleLevels.lean)).
When \(u=1\), [`pair_iff`](../Proofs/CompassPolePair.lean) proves
acceptance exactly for \(j=i,\ l=-k\), for every outside \(i\) and
every nonzero \(k\). The second label and exponent need no hypotheses.

## Two integral local tests

At \(z=1\), reuse the [five counters](../Proofs/CompassIncidenceRecurrence.lean).
Their `p` component \(P\) adds the contributions \(k\,i(i-1)\).
Acceptance forces \(P=0\) and a divisibility involving the second
derivative. At \(z=-1\), use the logarithmic derivative
\(D=z\,d/dz\). Write \(n=\lfloor i/2\rfloor,\ d=i\bmod2,\)
\(r=(1-2d)k,\ e=(-1)^k\). For any product of the \(G_i(k)\),
\(X(-1)=\operatorname{diag}(e,e,1)\) with the signs multiplied.
The five other [readings](../Proofs/CompassPoleData.lean) are
\[
   (a,u,c,p,q)=(DX_{00},DX_{12},DX_{20},D^2X_{10},D^2X_{20})\big|_{-1}.
\]
For a single power these are
\[
  (-re,\ 2(n+d)(e-1),\ -n(1-e),\
       -4(e-1)n(n+d),\ -n(1-e+2re)).
\]
The product law `join` is integral. [`word_test`](../Proofs/CompassPoleScan.lean)
requires \(c=0,\ p=\pm q\). Indeed the transverse coordinates vanish
at \(-1\), the derivative in row 1 is zero, and each orbit move
preserves the first surviving pair of coefficients up to signs.
An element of \(H\) contributes only
\((e,a,u,c,p,q)=((-1)^M,-M(-1)^M,4b,0,0,0)\) for some integer \(b\).

For [two outside labels](../Proofs/CompassPoleAlternatives.lean) put
\(m=\lfloor j/2\rfloor,\ f=j\bmod2,\ s=(1-2f)l,\ E=(-1)^M\).
The exponents have the same parity. In the even case
\(nrE+ms=0\). Combined with \(P=0\) this gives
\[
  K(i)=E K(j),\qquad K(i)=2n(1-2d)-1
\]
when \(k\ne0\). In the odd case \(m=En\) and
\(r+s+2M=\pm4(d-Ef+2b)\). These alternatives explain the bound
on distances. For \(u=1\), the only odd exceptions to the matched
and reflected labels reduce to [eight small cases](../Proofs/CompassPoleEight.lean)
excluded modulo seven. Equal penalties force opposite exponents,
where the earlier [reflection argument](../Proofs/CompassIncidenceOpposite.lean) applies.

## Recovering an omitted factor

The two contexts below are fixed walks \(v,w\). Let \(s,t\) be
their respective readings at \(-1\), and \(P_0=-P(v)-P(w)\).
Suppose \(Y(v)G_i(k)Y(w)\) is accepted with \(i\) outside and
\(k\ne0\). Then \(k\,i(i-1)=P_0\).

* For odd \(k\), the first derivative determines
  \(n=(t_c t_e-s_c)/2\). Given \(|k|\), the sign follows from
  \(P_0\), and just one of \(2n,2n+1\) works because the two
  penalties differ by \(4n\ne0\).
  [`repair_eq`](../Proofs/CompassPoleRepair.lean) proves that the
  integer formula `repair v w |k|` recovers both unknowns.
* For even \(k\), write \(P'=s_p t_e+2s_u t_c+s_e t_p\)
  and \(Q'=s_q t_e+2s_c t_a+t_q\). The [second derivatives](../Proofs/CompassPoleHole.lean)
  give \(k(i+D)=A\) where \(D=2s_c-d\) and
  \(A=(1-2d)(Q'\pm P')t_e\). Thus
  \(A i(i-1)=P_0(i+D)\). The four quadratics leave at most
  eight candidates. When \(A=0\), use \(i=-D\).
* [`insertions`](../Proofs/CompassPoleInsert.lean) combines the cases
  into at most ten pairs, independent of all input sizes. It uses
  integer square root and division and can include spurious entries.
  [`heads w`](../Proofs/CompassPoleHead.lean) gives at most eight
  pairs for \(G_i(k)uY(w)\) even when \(u\in H\) is unknown.
  [`head_mem`](../Proofs/CompassPoleBlank.lean) proves completeness.
  For odd \(k\) one has \(2n=\pm t_c\), and for even \(k\) one
  has \(t_c=0,\ -P(w)=\pm(t_q\pm t_p)K(i)\).

## More than two powers

[`Spells` and `partition`](../Proofs/CompassPolePartition.lean)
allow arbitrary elements of \(H\) between the displayed powers.
Their weighted penalty sum must vanish. If any exponent is odd,
the numbers \(|\lfloor i/2\rfloor|\) for the odd exponents must split
into two sublists of equal sum. If all are even, use instead
\(|k|\,|\lfloor i/2\rfloor|\) for every power. Lean doubles these
weights. This follows by composing \(c\) in the odd case and \(q\)
in the even case, keeping the signs of the intervening elements arbitrary.

For **three outside powers of the same absolute size**, the largest
of the three label weights is the sum of the others. Since
\(4N^2-2N\le i(i-1)\le4N^2+2N\) for \(N=|\lfloor i/2\rfloor|\),
the smaller two must both equal one. [`triple_pattern`](../Proofs/CompassPolePattern.lean)
forces two labels in \(\{-2,3\}\) with equal exponents and one in
\(\{-3,4\}\) with the opposite exponent. Without intervening factors,
the sign test leaves just six orders with odd exponents, all excluded
by [the norm modulo seven](../Proofs/CompassPoleTriple.lean).
If the middle power itself has label 0 or 1, the divisibility at
\(1\) forces reflected endpoints and odd exponents, and the test at
\(-1\) forces absolute size one. Then \(2i-1\mid 9\), leaving only
four starting labels. The same norm test excludes them.
[`all_three`](../Proofs/CompassPoleAllThree.lean) therefore covers
**any** middle label if the two ends are outside. Every accepted
reduced trimmed walk has [at least four letters](../Proofs/CompassPoleLength.lean).

## The sixth-root argument

Set \(N(a)=\bar a a\) in \(\mathbb Z[\zeta]\), with
\(\zeta^2=\zeta-1\). Normalize \(Z(x)=\zeta^{\sum r}X(x)(\zeta)\)
using the sum of the signed exponents \(r\) defined above.
For accepted \(x\), [`normalized_test`](../Proofs/CompassPoleSpace.lean)
gives \(Z(x)_{00}=1\). The invariant form has diagonal
\((1,1,-1)\) here and the vanishing sum in the orbit forces norm
one. To fix the phase, [`coordinates`](../Proofs/CompassPolePhase.lean)
uses
\[
  f(\zeta)\equiv f(-1)-(1+\zeta)Df(-1)\pmod3.
\]
The normalized corner has residue one, which specifies the unit uniquely.

Two consequences of this normalization enter the two-power proof.

1. The crossing acts modulo two by a weighted three-cycle. In the
   matrices of individual \(G_i(k)\), all four off-diagonal entries
   of row and column zero are even. The corner therefore multiplies
   modulo **four**. Its normalized residue is \(\zeta^{\delta_i k}\),
   where \((\delta_0,\dots,\delta_5)=(0,0,1,-2,2,-1)\) periodically.
   The six units are distinct modulo four. Thus
   [`charge_zero`](../Proofs/CompassPoleCharge.lean) requires
   \(\sum\delta_i k=0\bmod6\) even with arbitrary intervening
   elements of \(H\).
2. Let \(x,y\) be the two contexts in \(x^{-1}uy\). Write \(A=Z(x)\),
   \(B=Z(y)\), \(U=Z(u)\), \(a=A_{00}, b=B_{00}\), and let \(p,q\)
   be the transverse parts of the first columns of \(A,UB\).
   The Gram determinant gives the [chord identity](../Proofs/CompassPoleChord.lean)
   \[
        N(p_1 q_2-p_2 q_1)=N(a-b).
   \]
   If \(N(a)\ne1\), this determinant together with the known
   transverse pairing \(1-\bar a b\) determines \(q\).
   When also \(N(b)\ne1\), the action on that non-null vector and
   the determinant sign of the plane determine \(U\).
   Thus [`filling_matrices`](../Proofs/CompassPoleBound.lean) bounds
   the number of possible normalized matrices by
   \(4(2\lfloor\sqrt{4N(a-b)/3}\rfloor+1)\), using two bits and
   one bounded integer. This bounds specialized matrices only.
   For \(a=b\) and \(N(a)\ne1\) the first columns must agree.

Here is how these facts finish `exterior_pair`. Put
\(x=G_i(-k)\), \(y=G_j(l)\). The [explicit table](../Proofs/CompassPoleProfile.lean)
gives \(N(a)\ne1\) under the stated residue conditions.
For odd powers the charge parity and \(m=\pm n\) force equal or
reflected labels. For even powers use the keys \(K\). Equal keys
again give those labels. With opposite keys, the [integer constraints](../Proofs/CompassPoleDifferent.lean)
force \(M\) odd, the two label residues 3 and 4 in either order,
and both power residues equal to 2 or both to 4. In these cases
\(a=b\). Transporting the equal columns with plane determinant
\(-1\) would force \(U_{12}=\zeta-2\), contradicting
[evenness](../Proofs/CompassPolePlaneParity.lean).
See [`odd_no`](../Proofs/CompassPoleOddPlane.lean) and
[`third_mark`](../Proofs/CompassPoleThirdTurn.lean).

Equal or reflected labels imply \(l=-k\). Reflection now requires
\(3\mid k\) by charge. For \(k=3\bmod6\) the corners agree again,
but the [transverse columns](../Proofs/CompassPoleHalfTurn.lean)
have swapped divisibilities by eight. After division by four, the
two columns have different zero positions modulo two, and \(U\)
is diagonal modulo two. Hence [`reflected_six`](../Proofs/CompassPoleMirror.lean)
rules out reflection. Finally \(j=i\), so \(x=y\).
The derivative obstruction at \(1\) forces \(M\) even. The transverse
block of \(U\) has determinant one and fixes a non-null vector,
giving [`matched_matrix`](../Proofs/CompassPoleOutside.lean).

## Exact remaining statements and verification

[`Filtered`](../Proofs/CompassPoleReduction.lean) adds these restrictions
to the earlier trimmed words, with the same bounded Laurent scan.
[`letter_eq`](../Proofs/CompassPoleSuffix.lean) determines any erased
outside letter of an accepted word from the two remaining pieces.
In particular, delete the first letter. The remaining suffix \(w\)
has length at least three, with \(P(w)\ne0\) and \(c(w)\ne0\).
It fails the scan itself. Prepend `letter [] w` to form `restore w`.
The predicate `Seed w` also requires that `restore w` is filtered.

* `faithful_iff_seed` proves injectivity exactly when every seed
  fails the scan after restoration.
* `unfaithful_iff_seed` gives the existential alternative. For any
  successful seed, `seed_witness` proves both required properties of
  `testBraid (Y (restore w))`.

The number and size of the suffixes remain unbounded. Even the
two-power argument leaves the case of matched powers with a middle
word in the kernel of the normalized specialization, and the residue
classes outside the hypotheses need separate treatment.

All 64 `CompassPole` modules passed individual Lean checks and individual
`leanchecker` replays. Axiom audits of the reductions, witness, recovery,
counting and exclusion results found only `propext`, `Classical.choice`
and `Quot.sound`. No Comparator verdict is claimed.
