# Two commutators and a single Laurent polynomial

**Lean-verified reduction and image classification.** Import
[`Proofs.CompassMiddleWitness`](../Proofs/CompassMiddleWitness.lean) and
use `Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle`.
Use the [folding basis](fold-to-free-group.md)
\(a=\sigma_3\sigma_1^{-1}, b=\sigma_2 a\sigma_2^{-1}\) and write
\(W=\rho\circ\mathrm{foldFree}\). The [middle scalar](fold-compass-middle.md)
of a free word \(g\) is \(F_g=x+y+(1+z^{-1})c\) where \((x,y,c)\)
is the last column of \(X(g)\) in the normalized variable \(z=-t\).

## The two-image theorem

Consider **all free group elements** with both signed exponent sums
zero and
\[
                   F_g=z+1+z^{-1}-z^{-3}.
\]
This set is `fibre`. Free reductions count as the same element. Let
\[
                 s=b^{-1}aba^{-1},\qquad r=ba^{-1}b^{-1}a .
\]

* [`image_pair_iff` and `images_ne`](../Proofs/CompassMiddleTwo.lean)
  prove that the set of images of this fibre is exactly
  \(\{W(s),W(r)\}\), and that the two matrices differ.
* [`two_or_infinite` and `faithful_iff_pair`](../Proofs/CompassMiddleWitness.lean)
  prove that the fibre either consists of \(s,r\) alone or is infinite.
  It consists of \(s,r\) alone **if and only if** the original
  four-strand representation is faithful.
* [`unfaithful_iff_extra` and `witness`](../Proofs/CompassMiddleWitness.lean)
  turn any third free group element \(g\) in the fibre into a nonidentity
  braid in the kernel. Choose the matching image of \(y=s\) or \(y=r\)
  and take \(\mathrm{foldFree}(gy^{-1})\).

The two-image assertion is unconditional. The corresponding two-word
assertion remains to be proved or refuted. In particular these results
do not decide either target of `Challenge.lean`.

## From the first width to eight possible images

The [width gap](fold-compass-middle.md) leaves width four as the first
possibility after width one. The following argument works for any word
of width four, with no restriction on the number of letters.

Multiply by a power of \(b\) on the left to get \(X(g)(1)=I\). This
leaves \(F\) unchanged. With \(Z=z+z^{-1}\), \(U=1+z^{-1}\), the outer
eigenforms \(P=x+zy+Zc\) and \(M=x+z^{-1}y+z^{-1}Zc\) have the form
\(Zp,Zm\). Put \(N(h)=h(z)h(z^{-1})\). Recall that
\[
 N(F)=2+Z(N(p)+N(m)-1),\qquad F(1)=2,\quad p(1)=m(1)=1.
\]

For each Laurent polynomial \(h\) let \(R_i(h)\) sum coefficients at
exponents congruent to \(i\) modulo three. Then
\[
 R_0(N(h))=\sum_{i=0}^2 R_i(h)^2\ \ge h(1),\qquad
 R_0(Zh)=h(1)-R_0(h).
\]
Applying this to the norm identity gives \(R_0(N(F))\le2\). Thus every
residue sum of \(F\) is zero or one, even after an arbitrary shift
([`third_binary`](../Proofs/CompassMiddleBinary.lean)).
The [sums modulo four](../Proofs/CompassMiddleResidue.lean) in classes
\(0,1,2,3\) are \(1,0,0,1\).
Write the five coefficients from the lowest exponent up as \(A,B,C,D,E\).
The sums modulo four determine \(B,C,D,A+E\) once the starting residue
is known. The sums modulo three constrain \(A+D,B+E,C\) to zero or one.
Since \(A,E\ne0\), only two lists are possible
([`width_four`](../Proofs/CompassMiddleShapes.lean)).

| Lowest exponent modulo four | Coefficients in increasing order |
| --- | --- |
| 1 | \(-1,0,1,1,1\) |
| 2 | \(1,1,1,0,-1\) |

These lists give the same norm. Substitution yields
\(N(p)+N(m)=1+N(Q)\) with \(Q=-1+z^2+z^3\).
Their two coefficient sums of squares total four. An integral Laurent
polynomial of value one at one and energy at most two is a monomial.
The remaining polynomial has norm \(N(Q)\), and is a monomial shift
of \(Q\) or \(z^3 Q(z^{-1})\). To see this, its width is three, the
product of its extreme coefficients is \(-1\), and the coefficient at
lag two of its norm is \(-1\). Together with its value at one these fix
the interior coefficients ([`tri_digits`](../Proofs/CompassMiddleTri.lean)).

There are now three binary choices, namely the scalar list, which outer
factor is the monomial, and the orientation of the trinomial. First
derivatives at one show that any two realizations of one code differ
by a **common** shift of all three forms
([`Tagged.align_col`](../Proofs/CompassMiddleAlign.lean)).
Hence the quotient of the matrices preserves the last coordinate line
and must be an axis power.
[`eight`](../Proofs/CompassMiddleCosets.lean) proves that at most eight
image double cosets \(\langle W(b)\rangle W(g)\langle W(a)\rangle\)
occur. Existence of all eight is not claimed.

## Why the prescribed scalar leaves only two

Both exponent sums zero remove the two end powers
([`HasCode.closed_read`](../Proofs/CompassMiddleDegrees.lean)).
Write \(q=zm\), so the second outer form is \(z^{-1}Zq\).
For \(F=F_{ab}\), first moments give \(Dp(1)=Dq(1)=2\), with
\(D=z\,d/dz\). The extra condition comes from the opposite point
\(z=-1\). For **every** last column \(Dc(-1)=0\). In a crossing the
term added to the third component from a transverse component has
two factors vanishing at minus one, and the multiplier of the old
third component has zero derivative there. An axis step leaves it fixed.
Thus
\[
                     Dp(-1)+Dq(-1)=0 .
\]
See [`flat_last`](../Proofs/CompassMiddleMinus.lean) and
[`Turn.alternating`](../Proofs/CompassMiddleTurn.lean).

The monomial is \(z^2\), with derivative two at minus one. The shifted
trinomial with the required two derivatives is \(z^{-3}Q\). Reversing
it and shifting to fix the derivative at one gives derivative six at
minus one, excluding that orientation ([`Turn.options`](../Proofs/CompassMiddleOptions.lean)).
Swapping the first two column coordinates exchanges \(p,q\).
The two commutators realize this swap ([`other_tail`](../Proofs/CompassMiddleSeeds.lean)).
This proves the two-image theorem.

## A second characterization by the correlation sum

The [sampled score](fold-compass-middle.md) equals \(-2\) **exactly**
at width four ([`minus_two_iff`](../Proofs/CompassMiddleDeficit.lean)).
The converse needs no preliminary bound on exponents. A nonreference
image with score at least \(-2\) has one monomial outer factor and
another factor \(g\) of energy three. Then \(N(F)=2+ZN(g)\).
Write \(C_i(h)=[N(h)]_i\). For any polynomial of mixed signs,
\[
 C_1(h)+2\le C_0(h).
\]
Indeed the energy of \((1-z)h\) is twice the difference.
If at most two, the first difference can be supported only at the two
ends. All nonzero coefficients of \(h\) would agree
([`plateau`](../Proofs/CompassMiddlePlateau.lean)).
Both \(g,F\) have mixed signs, and \(C_0(F)\ge4\).
Now \(C_0(F)=2+2C_1(g)\) and \(C_1(F)=3+C_2(g)\) force \(C_1(g)=1\)
and \(C_2(g)<0\). A support of size at most three realizing distances
one and two has span at most three ([`span`](../Proofs/CompassMiddleSpan.lean)).
Thus the width of \(F\) is at most four, giving equality by the gap.

## Finiteness and checks

[`faithful_iff_finite`](../Proofs/CompassMiddleFinite.lean) works with
all width-four words of zero exponent sums. Faithfulness forces at most
eight such elements. A nonidentity free kernel element \(w\) would
supply infinitely many distinct \(w^n s\) in the smaller prescribed
fibre by torsion-freeness. The folding reduction and Nielsen exchange
ensure both signed exponent sums vanish for every kernel element.

The `CompassMiddle` modules were checked individually by Lean and
replayed individually by `leanchecker`. Axiom audits of the main
statements report only `propext`, `Classical.choice` and `Quot.sound`.
No full Comparator run was made.
