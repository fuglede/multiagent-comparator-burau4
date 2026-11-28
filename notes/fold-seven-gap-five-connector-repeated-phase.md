# A repeated phase at three positions of the five-arc connector

Take seven odd gaps, two multiple-reflection arcs, and all five
single-reflection arcs on the same connector. This time the five normalized phases are
\((a,b,a,c,a)\), with \(b\ne c\). The square has nonidentity matrix
for every such choice of phases and every pair of multiple-reflection
arcs. The equal case \(b=c\) is covered by the palindromic result.

## Normalized frame

Use \(z=-t\), \(s=-z-z^{-1}\), \(d=s-1\), \(q_0=1+z\),
\(\Delta=1-d^2=sq_0\bar q_0\), and
\(J=\operatorname{diag}(1,1,s)\). The bar inverts \(z\).
As before \(A=\operatorname{diag}(z^{-1},z,1)\), \(T_j=A^jTA^{-j}\),
\(S\) interchanges the first two coordinates, and \(B=ST\).
Normalize the common phase to zero and write \(w=c-b\), using
\(b,c\) for the shifted phases. The product is
\[
 G=H P K S,\qquad P=S T S T_b S T S T_c S T S .
\]
Conjugating the inverse by \(S\) swaps the multiple arcs, inverts
them, and reverses the connector. Thus the even multiple arc may
be taken to be \(H\). Applying Laurent inversion followed by
conjugation by \(\operatorname{diag}(1,1,z)\) sends \(S\) to \(S\),
\(T_j\) to \(T_{-j}\), and \(A\) to \(A^{-1}\). It preserves the
even and odd arc parities and sends \(w\) to \(-w\), so take \(w>0\).

At \(z=1\), \(G\) agrees with \(G_0=B^6S\). Therefore an
involutive \(G\) has trace one and a primitive integral norm-two
axis \(x\) with \(G=I-xx^*J\). Its first two specialized
coordinates have absolute values \(7,5\), from the reference
axis \(B^3(1,-1,0)^\mathsf T\) and the norm-two identity.
From \(G e_2=H P e_1\) and the first row of \(H\), obtain
\[
 -x_1\overline{x_2}=p_w=P_{11}
   =p_0+\Delta^2(z^w-1),\qquad
 p_0=-z^{-5}\Phi_5(z)\Phi_7(z).
\]
The first column also has plane component
\[
 \left(
 z^b d\Delta(s+z^w),\
 q_0\big[d^2+d^3+d^4-d\Delta(1+z^w)\big]
 \right)^{\mathsf T}.
\]
All three expressions follow by multiplying \(P e_1\). The
phase-inversion and column checks replay them as Laurent identities.

## Factorization of the overlap

Put \(A_0=(z+1)^4(z^2+1)^2\),
\(C_0=\Phi_5\Phi_7+zA_0\), and
\[
 W_w=C_0-z^{w+1}A_0=-z^5 p_w .
\]
For \(w\ge2\), \(\deg W_w=w+9\). Its reversal is
\(W_w^*=z^{w-1}C_0-A_0\), since \(C_0,A_0\) are reciprocal.
Thus \(z^{w-1}W_w-W_w^*=A_0(1-z^{2w})\).
The coprime \(C_0,A_0\) imply that every common factor of
\(W_w,W_w^*\) is cyclotomic and simple. At a common root,
\(z^w=1\) requires a root of \(\Phi_5\Phi_7\), while \(z^w=-1\)
requires a root of \(\Phi_5\Phi_7+2zA_0\). Checking all orders with
totient at most ten shows that the latter has no cyclotomic factor.
The only reciprocal factors are therefore \(\Phi_5\) when
\(5\mid w\) and \(\Phi_7\) when \(7\mid w\). No nonreciprocal
factor can occur with its reversal.

For \(w\ge30\), multiply \(-W_w\) by \((z-1)^3\) to obtain
\[
 F=z^{w+1}D-C,\quad D=A_0(z-1)^3,\quad C=C_0(z-1)^3 .
\]
Both blocks are anti-reciprocal and have leading coefficient one
and constant coefficient minus one. Their degrees are 11 and 13.
The disjoint blocks give \(F\) degree \(N=w+12\), with leading
and constant coefficients both one and squared coefficient norm 52.
The lag-one autocorrelation is 21.

Suppose \(F\bar F=F'\overline{F'}\) for another Laurent
polynomial. The extremes let us normalize \(F'\) by a signed
monomial to have degree \(N\), leading and constant coefficients
one. Cut it at \(m=\lfloor N/2\rfloor\) and write
\(F'=z^N a(z^{-1})+b(z)\) with \(\deg b<m\).
At degrees below \(m\), \(z^N F'\overline{F'}\) has the
coefficients of \(ab\). The corresponding coefficients of
\(z^N F\bar F\) are those of \(CD\), since the high block
reverses to \(-D\) and the low block is \(-C\).
Thus \(ab\equiv CD\pmod{z^{21}}\). The combined squared weight
of the two prefixes is at most 52, and their constants are both one.

The finite check enumerates every pair of length-21 prefixes in
this product congruence. At each step a single difference equation
determines the second new coefficient once the first is chosen.
The weight bound restricts each new coefficient to \([-7,7]\).
Exactly 16 pairs survive. Erasing the coefficients at index 20
leaves candidates supported through index 14. The only ones with
lag-one autocorrelation 21 are the true pair \((-D,-C)\) and its
swap, each already of weight 52. Every other baseline has combined
weight at least 50 and lag-one discrepancy at least seven. In a
compatible \(F'\), any added coefficients are at distances at least
20 from the ends. Thus they do not affect lag one by interacting
with a baseline coefficient. The remaining weight at most two
allows at most two coefficients of magnitude one, with total
mutual lag-one contribution at most one. This excludes the wrong
baselines. Therefore \(F'\) is \(F\) or its reversal up to signed
monomials.

If \(F=uv\), then \(u\bar v\) has the same norm as \(F\).
The rigidity just proved makes \(u\) or \(v\) reciprocal up to
units. Since no nonreciprocal factor in \(W_w\) occurs with its
reversal, \(W_w\) has only one nonreciprocal irreducible factor,
with multiplicity one. Such a factor exists by degree, since its
cyclotomic part has degree at most ten.

For \(1\le w<30\), divide by the predicted \(\Phi_5,\Phi_7\)
and compute irreducible factor degrees after square-free finite
field reductions. The intersections of proper degree subsets are
empty except at \(w=2\), which is handled below. Leading
coefficients are units, so integral factor degrees persist in
each reduction.

## Norm obstruction from a cyclotomic factor

If the overlap has only one irreducible factor it cannot split
into coordinates with absolute evaluations \(7,5\). Otherwise
the stated factors and their values at 1 show that at least one
axis coordinate is a Laurent unit times a lone \(\Phi_j\),
\(j\in\{5,7\}\). This also holds when both cyclotomics occur,
because the remaining nonsplit irreducible factor has value
of absolute value one.

For \(w\ge30\), choose \(\zeta=\exp(4\pi i/j)\), where
\(s(\zeta)>0\) and \(j\mid w\). The other axis coordinate
has modulus \(|p_w'(\zeta)/\Phi_j'(\zeta)|\).
The term \(\zeta p_0'(\zeta)\) is purely imaginary by
reciprocity, whereas the derivative of
\(\Delta^2(z^w-1)\) after multiplication by \(\zeta\)
is real and equals \(w\Delta^2(\zeta)\).
As \(|\zeta\Phi_j'(\zeta)|=j/|\zeta-1|\), the modulus is
at least \(w\Delta^2(\zeta)|\zeta-1|/j\).
For \(j=5\), \(0<d(\zeta)<2/3\), hence
\(\Delta(\zeta)>5/9\).
For \(j=7\), \(-3/5<d(\zeta)<0\), hence
\(\Delta(\zeta)>16/25\). The latter bound follows from the
cubic \(X^3+X^2-2X-1\) for \(X=2\cos(4\pi/7)\), whose
root in \((-1,0)\) is smaller than \(-2/5\).
In both cases \(|\zeta-1|>\sqrt2\), and the lower bound is
strictly larger than \(\sqrt2\). This contradicts norm two
at the positive Hermitian specialization.

For \(1\le w<30,\ w\ne2\), the same factor distributions
are either impossible by evaluation at 1 or excluded by
exact rational \(X=z+z^{-1}\in(-2,0)\) witnesses to
\(|x_1|^2+|x_2|^2>2\).
The norm of the overlap in the trace variable is
\[
 N(p_w)=p_0^2+\Delta^2(\Delta^2-p_0)(2-C_w(X)),
 \qquad C_w(X)=z^w+z^{-w}.
\]
A normalized lone \(\Phi_j\) has squared norm equal to the
square of its centered trace polynomial \(z^{-(j-1)/2}\Phi_j\).
The other squared norm is the quotient of \(N(p_w)\) by
this square. All computations at the rational witnesses
are exact.

## The difference two

For \(w=2\),
\[
 W_2=f g,\qquad
 f=1+z+2z^2+2z^3+z^4,\qquad
 g=1+2z+3z^2+2z^3-z^5-z^6-z^7.
\]
Both are irreducible modulo two and \(f(1),g(1)=7,5\),
so normalize \(x_1=f,\ x_2=z^5\bar g\).
The norm-two equation gives
\[
 N(x_3)=(X+2)(X+1)^2(1+2X+X^2-X^3)
       =N(dq_0)N(\gamma),
 \qquad \gamma=1-z-z^3 .
\]
Here \(\gamma,\bar\gamma\) are distinct irreducibles up to
units by the rational root test and support. They are
coprime to \(d,q_0\). Unique factorization gives
\(x_3=\epsilon z^k d q_0\gamma'\), with
\(\gamma'=\gamma\) or \(\bar\gamma\).

Write \(Q=1-N(p_2)\). Let
\[
 U=d\Delta(s+z^2),\qquad
 V=q_0[d^2+d^3+d^4-d\Delta(1+z^2)] .
\]
The plane vector of \(P e_1\) is \(v=(z^b U,V)\), and that of
\(G e_2\) is \(y=(1-N(x_2),-x_3\bar x_2)\).
Both have norm \(Q\) for \(J_2=\operatorname{diag}(1,s)\).
The determinant-one plane matrix of \(H\) sends \(v\) to \(y\),
and also sends \(v^\perp=(-s\bar v_2,\bar v_1)\) to \(y^\perp\),
since the corresponding pair determinants are \(Q\).
Its lower left entry is \((y_2\bar v_1-\bar y_1 v_2)/Q\).

The exact factorization
\[
 Q=X(X+2)(X+1)^2\, R(X),\qquad
 R=X^7+2X^6-3X^5-8X^4-4X^3-3X^2-2X-1
\]
shows that \(Q\) vanishes at some real \(\rho\) in
\((1261481/10^6,1261482/10^6)\). In fact
\(R(\rho+\rho^{-1})\) has opposite signs at the two interval
endpoints. Laurent integrality of the lower left entry gives
at this root
\[
 \epsilon\rho^{k-b}
 =-\frac{(1-N(x_2))V}{d q_0\gamma'\bar x_2\bar U}.
\]
Rational interval evaluation, summing endpoint bounds for
each Laurent monomial, proves that the denominator does
not vanish. It bounds the quotient strictly between
\(\rho^7,\rho^8\) for \(\gamma'=\gamma\), and between
\(\rho^{16},\rho^{17}\) for \(\gamma'=\bar\gamma\).
Neither is a signed integral power. This excludes the
remaining difference and establishes the claimed family.

## Replay

The replay checks the Laurent formulas, the norm-prefix cutoff,
the finite factor degrees and norm tests, and the rational
inequalities at difference two. The arguments for the large
differences and the reduction to the pole are paper deductions.

    python3 -B notes/fold-seven-gap-five-connector-repeated-phase/check.py
