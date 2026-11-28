# A palindromic four-arc connector at seven odd gaps

Assume seven odd gaps and exactly two multiple-reflection arcs.
The five single-reflection arcs split into a four-arc connector
with phases \((a,b,b,a)\) and a one-arc connector with an
independent phase. Then the matrix square differs from identity
for every phase and for arbitrary nonzero interior powers.

## Reduction to a reciprocal norm product

Use the normalized reflection frame of the three- and five-gap
proofs. Let \(z=-t\), \(X=z+z^{-1}\), \(s=-X\), \(d=s-1\),
\(q_0=1+z\), \(\Delta=1-d^2=sq_0\bar q_0\), and
\(J=\operatorname{diag}(1,1,s)\). Write \(T_i=A^iTA^{-i}\) and
\(B=ST\), with \(S\) the first-two-coordinate swap. Put
\(V_m=B^mS=S(TS)^m\).

Normalize the long connector's outer phase to zero and let \(h\)
be that phase minus its inner phase. Let \(a\) now denote the
shifted lone phase. Then
\[
 G=H P K Q,\qquad
 P= S T S T_{-h} S T_{-h} S T S,\qquad Q=S T_a S .
\]
Both \(P,Q\) are reflections. The two multiple arcs have
opposite parity and fix \(e_1\). Conjugating the inverse by \(Q\)
swaps the arcs and preserves \(P,Q\), so take the even arc to
be \(H\). At \(z=1\), a putative involution \(G\) is
\(G_0=V_4T V_1=B^6S\). It has trace one and a primitive integral
norm-two negative axis \(x\); its first entry has absolute
value \(7\) at \(z=1\).

Put \(R=H K\). As \(H^{-1}GH=P(K Q H)\), the reflection \(P\)
reverses \(K Q H\), whose trace therefore is reciprocal.
Cyclic trace gives the same for \(RQ\). The plane block of \(R\)
has determinant \(-1\). If its upper left entry is \(d_R\),
the skew-adjoint part \(R-R^\dagger\) is zero on the first line
and is \((d_R-\bar d_R)I\) on the plane. This follows directly
from the inverse adjugate and Hermitian isometry equation.
Since \(Q=Q^\dagger\), the trace difference of \(R Q\) is
\((d_R-\bar d_R)(1-Q_{11})\).
Here \(1-Q_{11}=1-d\ne0\), so \(d_R=\bar d_R\), making the
plane trace of \(R\) zero and \(R^2=I\).
The even plane action is faithful, and torsion in the vertex
free product implies \(H K\) is conjugate to \(T\). Let \(r\)
be its primitive Laurent norm-two axis, lying in the plane.

Let \(q\) be the integral norm-two axis of \(Q\), and \(v\)
the transported integral norm-two axis of \(H P H^{-1}\).
Their first entries are
\[
 \theta=q_1=-z^a\overline{q_0},\qquad
 \alpha=v_1=d-\Delta z^h.
\]
For the second formula conjugate the swap \(S\) by
\(S T S T_{-h}\); multiplication on \((1,-1,0)^{\mathsf T}\)
gives the stated first entry. The first row of \(H\) fixes
this coordinate.

The reflection with axis \(v\) reverses \(R Q\).
The fixed line of \(R Q\) is the perpendicular to the span
of \(r,q\), by comparing \(Qy=Ry\) and using independence of the
two axes. The form is anisotropic because it is positive definite
on an open unit-circle arc. The reversing reflection fixes the
line, since acting by minus one there would make it commute
with \(R Q\), forcing the latter to be an involution.
In fact \(R,Q\) are noncommuting since their axes are independent
and have nonzero pairing, as at \(z=1\) where \(r\) has plane
coordinates \(\pm(-2,1)\) and \(q=(-2,0,1)^{\mathsf T}\).
Thus \(v\) is in the span, and
\[
 v=\frac{\alpha}{\theta}\,q+\frac{\gamma}{\theta}\,r
\]
for a Laurent integral \(\gamma\). Indeed \(\gamma r\) is
integral and the coordinates of \(r\) are coprime.

Put \(U=N(\theta)=X+2\), \(E=N(\alpha)\), \(F=N(\gamma)\),
and \(L=N(x_1)\). For the diagonal calculation write
\(a'=\alpha/\theta,\ b'=\gamma/\theta,\ c'=q^*Jr\).
Then \(v=a'q+b'r\). Expanding the first entry of
\((I-vv^*J)(I-r r^*J)(I-q q^*J)\) gives
\[
 G_{11}=1-U+U\bigl(N(a')(1-N(c'))-a'\overline{b'c'}\bigr).
\]
The entry is reciprocal, so \(u=\overline{a'}b'c'\) is
reciprocal. Since \(v\) has norm two, \(N(a')+N(b')+u=1\).
It follows that
\[
 U u=U-E-F=\bar\alpha\gamma c',
 \qquad
 L F=(U-E)^2 .
\]
For the product identity, substitute \(u=1-N(a')-N(b')\)
in \(L/U=1-N(a')+N(a')N(c')+u\) and multiply by \(F/U=N(b')\).
The final term uses \(N(a')N(b')N(c')=u^2\).

The values at \(z=1\) are \(U=4,\ E=25,\ L=49\), so \(F=9\).
Also \(F-U\) is divisible by both \(\bar\alpha\) and
\(\alpha\). The product identity shows \(L-U\) is divisible
by the same lcm after canceling \(U\), which is coprime to the
lcm because \(\alpha(-1)=1\).

## All nonzero phase differences

Use the reciprocal subring \(\mathbb Z[X]\) and take \(h>0\)
for computing norms and gcds, since reversing \(h\) exchanges
\(\alpha,\bar\alpha\).
Their difference is \(-\Delta(z^h-z^{-h})\).
No root of \(\Delta\) is a root of \(\alpha\), so common
roots must be roots of unity with \(z^h=\pm1\).
When \(z^h=1\), the equation \(d-\Delta=0\) is
\(X^2+X-1=0\), giving precisely primitive fifth roots.
When \(z^h=-1\), the equation \(d+\Delta=0\) is
\(X^2+3X+1=0\). One conjugate root is below \(-2\),
which rules out this polynomial for \(X=z+z^{-1}\) with
\(z\) a root of unity. The common factors are simple since
\(z^{2h}-1\) is square-free. Thus a reciprocal representative
of the lcm is \(D=E/g\), where \(g=X^2+X-1\) if \(5\mid h\)
and \(g=1\) otherwise.

The degree \(m=\deg E\) equals the span of \(\alpha\).
For \(h\ge2\) the endpoints of \(d-\Delta z^h\) give
\(m=h+3\), and for \(h=1\) it is \(3\).
Let \(e=\deg g\in\{0,2\}\).
Write \(F=U+D F_1,\ L=U+D L_1\), with two nonzero quotients
by their values at \(X=2\). Since \(\deg D=m-e>1\), the norm
product gives \(\deg F_1+\deg L_1=2e\) and
\[
 U(F_1+L_1+2g)=D(g^2-F_1L_1).
\]
The left side has degree at most \(1+2e\), strictly less
than \(\deg D\). If \(e=2\), use \(h\ge5\) to get
\(\deg D\ge6>5\). If \(e=0\), use \(m\ge3\).
It follows that \(F_1=L_1=-g\), contrary to \(F(2)=9\) and
\(L(2)=49\). This excludes every nonzero \(h\).

## Zero phase difference with the lone phase arbitrary

When \(h=0\), \(P=V_4\). Keep \(U=X+2\) and put
\[
 A_5=X^2+X-1=z^{-2}\Phi_5,\qquad
 A_7=X^3+X^2-2X-1=z^{-3}\Phi_7.
\]
Then \(E=A_5^2\) and \(E-U=(X+1)A_7\).
Let \(u=Qe_1\) and \(b_0=(Qx)_1\).
From \(G u=H P e_1\), the first coordinate gives
\(x_1\bar b_0=E-U\).
The values at \(z=1\) identify \(x_1\) with \(\Phi_7\) up to
a Laurent unit. Scale \(x\) to make \(x_1=A_7\). Then
\(b_0=-d\), and the first row of \(Q\) gives
\[
 d x_1+s\bar q_0 z^a x_3=-d,\qquad
 x_3=d q_0(X-1)z^{-a}.
\]
The reference axis of \(G_0\) is
\(x_0=(A_7,A_5,-z^{-2}[6])\), where \([j]=1+\cdots+z^{j-1}\).
The third coordinate just found is \(z^{-a}x_{0,3}\).
The norm-two identity then gives \(N(x_2)=N(A_5)\), hence
\(x_2=\epsilon z^k A_5\) by cyclotomic factorization.
With \(D_3=\operatorname{diag}(1,\epsilon z^k,z^{-a})\)
we get \(G=D_3G_0D_3^{-1}\). We also have
\(Q=D_3 V_1 D_3^{-1}\), since \(V_1\) fixes the second line.
Consequently \(G u=D_3 V_4e_1=D_3 P e_1\), so \(D_3^{-1}H\)
fixes the plane component \(w\) of \(V_4 e_1=B^5e_1\).

Its determinant \(\nu\) is a signed monomial. The isometry on
the plane is \(\nu I+(1-\nu)w w^*J_2/Q_w\), where
\(Q_w=w^*J_2w=1-y_5^2\) and \(y_5=1-z^{-4}[5]^2\).
The polynomial \(2z^4-[5]^2\) has degree eight, constant
coefficient \(-1\), and value \(-23\) at 1. It cannot be
a signed product of cyclotomic polynomials, since such a
product with this value would contain a factor
\(\Phi_{23^j}\) of degree at least 22. Therefore \(Q_w\) has
a nonzero root \(\rho\) which is not a root of unity.
The second plane coordinate of \(w\) is \(z^{-3}[5][4]\),
nonzero at both \(\rho,\rho^{-1}\), and \(s(\rho)\ne0\).
Laurent integrality of the
second diagonal after clearing the denominator forces
\(\nu(\rho)=1\), so \(\nu=1\).
The even arc \(H\) is thus diagonal on the plane and belongs
to the stabilizer \(\langle A\rangle\), contradicting its
reduced word with nonzero interiors.

## Replay

The exact Laurent check verifies both axes, the overlap, its
initial and final coefficients at small difference, the generic
diagonal and norm-product identities, and the noncyclotomic
pole data. The trace, gcd and degree arguments are paper proofs.

    python3 -B notes/fold-seven-gap-palindromic-four-connector/check.py
