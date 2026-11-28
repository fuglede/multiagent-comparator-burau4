# Opposite connector phase differences at seven odd gaps

Consider a cyclically reduced odd reflection word with seven odd gaps.
Suppose two arcs contain several copies of the chosen reflection \(T\)
and the other five arcs each contain one. Put three simple arcs in
one connector and two in the other. After Laurent normalization let
\(r=a_1-a_3\) be the outer phase difference of the three-arc connector
and \(c=c_1-c_2\) the phase difference of the two-arc connector.
This word has no identity square when \(c=-r\), with no restriction
on the remaining phases or on the two arbitrary interior words.

## The overlap and its seventh factor

Use the [normalized frame and Gram equations](fold-seven-gap-palindromic-three-connector.md#normalized-reflection-and-gram-constraint).
Put \(s=-z-z^{-1}\), \(d=s-1\), \(q_0=1+z\),
\(\Delta=1-d^2=sN(q_0)\), and \(N(f)=f\bar f\), where the bar inverts \(z\).
For a candidate involution let \(a,b\) be the two transported first
coordinates of its norm-two negative axis. With the connector first
entries \(p=d^2-d\Delta z^r\), \(q=\Delta z^c\), one has
\[
 a\bar b=w=\bar q-p,\qquad
 N(\eta)=s(2-N(a)-N(b)-pq-\overline{pq}).
\]
Here \(\eta\) pairs the axis with the Gram complement vector
\((0,s\bar u_3,-\bar u_2)^{\mathsf T}\) for \(u=Q^{-1}e_1\) in the form
\(J=\operatorname{diag}(1,1,s)\). In particular \(f=\eta/s\) is Laurent
integral, because both nonzero terms of the pairing have a factor \(s\).
The [unit-axis exclusion](fold-seven-gap-three-two-unit-axis.md) already
settles any partition with a Laurent unit coordinate.

For \(c=-r\), write \(D_4=1+z+z^2+z^3\), \(D_3=1+z+z^2\), and
\(F=z^{-3}\Phi_7(z)\). Then
\[
 w=\Delta s z^r-d^2=z^{-2}(z^{r-1}D_4^2-D_3^2)
   =F+\Delta s(z^r-1).
\]
We use the identities \(\Delta s=N(D_4)\), \(d^2=N(D_3)\), and
\(D_4^2-zD_3^2=\Phi_7\). At \(r=0\) the overlap is \(F\) itself, so a
unit coordinate is forced. Laurent inversion takes \(r,c\) to
\(-r,-c\) in the overlap and preserves the norm equation, so the
factor and norm arguments below take \(r>0\).

The polynomials \(D_3,D_4\) are coprime. A common root of \(w,\bar w\)
therefore satisfies \(z^{2r}=1\), by eliminating their nonvanishing
coefficients \(\Delta s,d^2\). In fact, for
\(W=z^{r-1}D_4^2-D_3^2\) the degree-\((r+5)\) reversal satisfies
\[
 z^{r-1}W^\vee-W=(1-z^{2r})D_3^2.
\]
At a root on the unit circle, \(\Delta s=N(D_4)>0\) and
\(d^2=N(D_3)>0\), so \(z^r=1\) and \(F=0\). Thus the sole possible
reciprocal irreducible factor of \(w\) is \(\Phi_7\). It occurs simply
exactly when \(7\mid r\), by the displayed common-divisor identity.
The same argument excludes opposite reciprocal pairs of
nonreciprocal factors.

An axis coordinate cannot be associate to \(F\) for positive \(r\).
Such an assignment requires \(7\mid r\). At
\(\zeta=e^{4\pi i/7}\), write \(h=w/F\). Since \(F\) is reciprocal,
\(\zeta F'(\zeta)\) is purely imaginary. Differentiating the formula for
\(w\) at \(\zeta\) gives
\[
 h(\zeta)=1+\frac{r\Delta(\zeta)s(\zeta)}{\zeta F'(\zeta)},\qquad
 |\zeta F'(\zeta)|=\frac{7}{|\zeta-1|}.
\]
The two coordinate norms there are \(0,|h(\zeta)|^2\), and
\(p=q=\Delta\), so the norm numerator becomes
\[
 1-\Delta^2\left(2+\frac{r^2s^2|\zeta-1|^2}{49}\right).
\]
Let \(v=2\cos(4\pi/7)\). It is the root in \((-1,0)\) of
\(v^3+v^2-2v-1\), which is decreasing there and negative at
\(-3/7\). Hence \(d=-1-v>-4/7\), \(\Delta>33/49\), and \(s>3/7\).
Also \(|\zeta-1|^2=2-v>2\) and \(r\ge7\). The subtracted term exceeds
\((33/49)^2(2+2(3/7)^2)>1\). This would make \(N(\eta)<0\) on the
unit circle, since \(s>0\) there.

## The two-binomial norm certificate

Both parity arguments use a polynomial of the form
\(C=z^N\bar U+V\), with \(U=1-z^i\) and \(V=\epsilon(z^j-1)\),
where \(\epsilon=\pm1\). The two blocks are disjoint in each range
where we use this argument, so the coefficient square sum is four.
Suppose \(Y\bar Y=C\bar C\). The extreme coefficients of the norm
allow us to multiply \(Y\) by a signed Laurent monomial to make it
an ordinary polynomial of degree \(N\) with leading coefficient one
and constant \(-\epsilon\). Split it as \(Y=z^N\bar A+B\), where
\(B\) consists of the coefficients of degrees below \(\lceil N/2\rceil\).
Thus \(A(0)=1\), \(B(0)=-\epsilon\). The low coefficients of
\(z^NY\bar Y\) through degree \(\lceil N/2\rceil-1\) come from \(AB\),
since \(z^NN(A)\), \(z^NN(B)\), and \(z^{2N}\bar A\bar B\) begin at
that cutoff or above.
The same is true of \(UV\) for \(C\) in the ranges below.

For \((i,j)=(4,3)\) the checker enumerates all length-eight prefixes
satisfying the resulting product congruence modulo \(z^8\) and
coefficient square sum at most four. For \((i,j)=(8,6)\) it does
so at length fifteen. In each step the new coefficients satisfy
one linear equation from the product coefficient. Their absolute
values are at most one because the two constant terms consume
weight two. The only surviving pairs are \((U,V)\) and the signed
swap \((-\epsilon V,-\epsilon U)\). Both consume all the weight, so
there are no remaining coefficients. Thus \(Y\) is equal up to a
unit to \(C\) or its reversal.

In all applications below the common roots with the reversal are
roots of unity. Consequently there can be no paired reciprocal
nonreciprocal irreducibles. If the polynomial had two nonreciprocal
irreducible factors, one could split them between two factors and
reverse one factor to obtain a same-norm polynomial different up to
units from the original and its reversal. Therefore the nonreciprocal
part is irreducible whenever the polynomial is nonreciprocal.

## Odd differences

Write \(r=2h+1\). Up to a Laurent unit the overlap is the product
of the coprime polynomials \(F_-=z^hD_4-D_3\) and \(F_+=z^hD_4+D_3\).
At \(r=1\), \(F_-\) is a monomial and \(F_+\) is the monic cubic
\(z^3+2z^2+2z+2\), which has no integer root among \(\pm1,\pm2\).
Thus a unit is forced in this case. For \(h\ge1\), the possible
seventh factor occurs in \(F_+\) since \(7\mid r\) gives
\(h\equiv3\pmod7\) and \(z^3 D_4=-D_3\) at primitive seventh roots.

Multiplying \(F_\pm\) by \(z-1\) gives the two-binomial form
\(z^h(z^4-1)\pm(z^3-1)\) of degree \(N=h+4\).
For \(h\ge12\) its blocks are disjoint and \(\lceil N/2\rceil\ge8\).
It is nonreciprocal because the two block widths differ. The
norm certificate gives one nonreciprocal factor for each sign.
For \(h=1,\ldots,11\), the exact modular degree intersections give
the same result after dividing out \(\Phi_7\) if it occurs, except
that at \(r=7\) the plus factor is exactly \(\Phi_7\). At \(r=7\),
the unit exclusion and the seventh-factor norm inequality already
cover every partition.

For the remaining odd cases a nonunit partition either assigns
\(F_-,F_+\) to the two coordinates up to units and conjugation or,
when \(7\mid r\), moves the seventh factor from the plus factor to
the minus factor. All partitions assigning the seventh factor
alone have already been excluded. Here and below the norm is
unchanged by conjugation or a signed Laurent monomial.

Put \(z=-e^{iu}\). One has \(w(-1)=-1\), so the two coordinate norms
have expansions \(1+A u^2+O(u^4)\), \(1+B u^2+O(u^4)\), with integer
coefficients \(A,B\). Expanding \(p,q\) gives
\(1-N(p)-N(q)=d^2\Delta N(d+z^r)\). Substituting \(N(a)N(b)=N(w)\)
into the Gram norm yields
\[
 N(f)=d^2 N(q_0)N(d+z^r)+\frac{(N(a)-1)(N(b)-1)}s.
\]
Since \(r\) is odd, \(d=1+O(u^2)\), \(s=2+O(u^2)\),
\(N(q_0)=u^2+O(u^4)\), and \(N(d+z^r)=r^2 u^2+O(u^4)\).
Thus the coefficient of \(u^4\) is \(r^2+AB/2\). It must be a
nonnegative integer square, since the expansion forces the Laurent
polynomial \(f\) to be divisible by \((z+1)^2\) and the coefficient
is \((f/(z+1)^2)(-1)^2\).

Let \(\tau=(-1)^h\). Direct expansion gives
\(z^hD_4=\tau(-2iu+(r+2)u^2)+O(u^3)\) and
\(D_3=1+iu-3u^2/2+O(u^3)\). Hence the quadratic coefficients of
\(N(F_\pm)\) are \(2\pm2\tau r\), so the natural split gives
\(r^2+AB/2=2-r^2<0\). The quadratic coefficient of \(N(\Phi_7)\)
is \(-12\), from \(F=1-2\cos u+2\cos(2u)-2\cos(3u)\) at this
specialization. Moving the seventh factor to the minus factor
changes the coefficients to \(-10-2\tau r,14+2\tau r\), giving
\(-r^2-24\tau r-70\). An odd multiple of seven above seven is at
least 21, and \(-r^2+24r-70\le-7\) there. Both splits violate
nonnegativity.

## Even differences

For even \(r>0\), set \(m=r-1\), which is odd. Pull back \(W\) by
\(z=y^2\), giving two coprime factors
\[
 U_\pm(y)=y^mD_4(y^2)\pm D_3(y^2).
\]
They are exchanged up to a sign by \(y\mapsto-y\). Any common
root of \(U_\pm\) and its reversal maps under squaring to a common
root of \(W\) and its reversal, so is a root of unity.

For \(r\ge22\), multiply each factor by \(y^2-1\) to get
\(y^m(y^8-1)\pm(y^6-1)\). The degree \(N=r+7\ge29\) gives
\(\lceil N/2\rceil\ge15\), and the two-binomial certificate applies.
The unequal widths of the disjoint blocks give nonreciprocity, so
each \(U_\pm\) has one nonreciprocal factor. Since these two factors
are exchanged by \(y\mapsto-y\), any factor pulled back from \(W\)
contains both or neither. A factor whose pullback contains neither
is reciprocal. The leading and constant coefficients of \(W\) are
\(1,-1\) and \(W(1)=7\), so neither sign of its reversal equals \(W\).
Therefore it has exactly one nonreciprocal irreducible factor. For \(r=2,4,\ldots,20\), modular
factor degrees give this conclusion after removing \(\Phi_7\) at
\(r=14\).

The factorization for each even \(r\) therefore forces a unit
coordinate or a coordinate associate to the seventh factor. Both
possibilities have already been excluded.

## Verification

The factor reductions and norm obstructions are paper arguments.
The finite degree intersections, both prefix cutoffs, and the
finite local coefficient controls replay with exact arithmetic
outside Lean.

```sh
python3 -B notes/fold-seven-gap-three-two-opposite-phases/check.py
```
