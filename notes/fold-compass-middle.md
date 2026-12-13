# A single Laurent scalar and a sharp gap

**Lean-verified reduction.** Import
[`Proofs.CompassMiddleSharp`](../Proofs/CompassMiddleSharp.lean).
The theorems below are in
`Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle`.
Use the [folded free generators](fold-to-free-group.md) \(a,b\), write
\(W=\rho\circ\mathrm{foldFree}\), and use the normalized matrix \(X(g)\)
in the variable \(z\). Equality of normalized matrices is equivalent
to equality of \(W\)-images by `Spectrum.rho_eq`.

For the last column \(v=(x,y,c)\) of \(X(g)\) take

\[
                 F_g=x+y+(1+z^{-1})c.
\]

[`observable_left` and `observable_right`](../Proofs/CompassMiddleOrbit.lean)
give \(F_{b^i g a^j}=F_g\) for all integers \(i,j\).
Put \(U=1+z^{-1}\), \(Z=z+z^{-1}\). Width means the difference of the
largest and smallest exponents with nonzero coefficients.

The [width-four classification](fold-compass-width-four.md) proves that
one specified scalar has exactly two images at zero exponent sums, and
turns a third word into a nonidentity kernel braid.

## What the scalar recognizes

For **every** \(g\) exactly one row applies.

| Condition in the image | Scalar | Width |
| --- | --- | --- |
| \(W(g)=W(b^i a^j)\) for some \(i,j\) | \(F_g=U\) | 1 |
| No such equality | \(F_g\) has a negative coefficient | at least 4 |

See [`exact_value`](../Proofs/CompassMiddleCriterion.lean),
[`negative_iff` and `gap_iff`](../Proofs/CompassMiddleGap.lean).
The width bound is sharp. For \(g=ab\) the scalar is
\(z+1+z^{-1}-z^{-3}\) ([`sharp`](../Proofs/CompassMiddleSharp.lean)).

The distinction between image and word matters.
[`faithful_iff_negative` and `faithful_iff_gap`](../Proofs/CompassMiddleGap.lean)
give two equivalent targets for the original challenge. For **every** free
word \(g\) outside \(\langle b\rangle\langle a\rangle\), prove either that
\(F_g\) has a negative coefficient or that its width is at least four.
The results here do not establish this universal assertion. A counterexample
would give a nontrivial kernel element \(g(b^i a^j)^{-1}\) in the fold.

## Why one scalar suffices

Left multiply by a power of \(b\) so \(X(g)(1)=I\) (`centre`).
The [three eigenforms](fold-compass-modes.md) are

\[
 P=x+zy+Zc,\qquad F=x+y+Uc,\qquad M=x+z^{-1}y+z^{-1}Zc.
\]

The [orbit divisibilities](../Proofs/CompassMiddleOrbit.lean) give
\(P=Zp,\ F=Uf,\ M=Zm\), with \(p(1)=f(1)=m(1)=1\)
([`factors`](../Proofs/CompassMiddleFactors.lean)). Write
\(N(h)=h(z)h(z^{-1})\). The [Hermitian identity](../Proofs/CompassMiddleIdentity.lean)
takes the form

\[
                N(F)=2+Z\big(N(p)+N(m)-1\big).
\]

If the width of \(F\) is at most one, the width of \(f\) is zero.
Thus \(f=z^k\) and \(N(p)+N(m)=2\). The constant coefficient of each
norm is the sum of squares of the integral coefficients. Each sum must
be one, so \(p=z^i,\ m=z^j\) ([`binary_units`](../Proofs/CompassMiddleSupport.lean)).
Taking first derivatives of the eigenforms at one gives \(i=k,\ j=k-1\).
Inverting the eigenforms gives \(x=y=0\) ([`line`](../Proofs/CompassMiddleLine.lean)).
The other two columns are then an orthogonal integral pair of norm one
in the first two coordinates. Their values at one exclude a permutation.
The [matrix is diagonal](../Proofs/CompassMiddleAxis.lean), hence an
axis power by `Spectrum.diagonal_axis`. Undoing the left multiplication
proves the first row.

## A sign certificate at distances three modulo four

Let \([h]_i\) denote a coefficient. Define \(S(h)\) to sum the coefficients
at indices \(i\) with \(|i|\equiv3\bmod 4\), counting both signs. The
[mask identity](../Proofs/CompassMiddleMask.lean) is

\[
             2S(Zh)=h(1)+h(-1)-2[h]_0 .
\]

Indeed the indicators at \(i-1,i+1\) sum to one for every nonzero
even \(i\), and to zero otherwise. For \(h=N(p)+N(m)-1\) both values
are one by the Hermitian identity and \(F(1)=2,\ F(-1)=0\). Therefore

\[
 S(N(F))=2-\sum_i [p]_i^2-\sum_i [m]_i^2\le 0 .
\]

[`score_nonneg_iff`](../Proofs/CompassMiddleScore.lean) shows equality
is equivalent to the first row. Otherwise some autocorrelation at a
positive distance \(3,7,11,\ldots\) is negative. Hence two coefficients
of \(F\) at such a distance have opposite signs
([`opposite_iff`](../Proofs/CompassMiddleSigns.lean)).

Finally \(F\equiv U\bmod(z^4-1)\) by [`observable_period`](../Proofs/CompassMiddlePeriod.lean).
For a left axis step the changes in the first two coordinates contain
the factor \((1-z)B(0)=(z^4-1)z^{-2}\) up to units, and a crossing
leaves \(F\) unchanged. The coefficient sums in classes \(0,1,2,3\)
modulo four are consequently \(1,0,0,1\). Each negative coefficient
has a positive partner **in its own class** ([`partner`](../Proofs/CompassMiddleResidue.lean)).
This second pair proves the width gap.
