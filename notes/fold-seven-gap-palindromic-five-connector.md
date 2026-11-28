# A palindromic five-arc connector at seven odd gaps

Consider a cyclically reduced odd reflection word cut at seven odd
gaps of one color. Exactly two arcs contain more than one occurrence
of the color. Suppose the five single-reflection arcs lie between
those two arcs on one side and have phases \((a,b,c,b,a)\) after the
[odd-cycle normalization](fold-five-reflection-gaps.md).
Then the matrix square differs from the identity for every choice
of phases and for all lengths and nonzero internal powers.

## Reduction to three reflections

Work in \(R=\mathbb Z[z,z^{-1}]\) with \(z=-t\), and let the bar
invert \(z\). Put \(s=-z-z^{-1}\), \(d=s-1\), \(q_0=1+z\), and
\(J=\operatorname{diag}(1,1,s)\). Write
\(A=\operatorname{diag}(z^{-1},z,1)\), \(T_i=A^i T A^{-i}\), \(S\)
for the first-two-coordinate swap, and \(B=ST\).
A common plane phase shift sets \(a=0\). Let \(h=c-a\), and write
\(b\) for the shifted middle pair phase. The normalized product is
\[
 G=H P K S,\qquad P=S T S T_b S T_h S T_b S T S .
\]
The two multiple-reflection arcs \(H,K\) fix the first coordinate
and have opposite parity since there are five simple arcs, seven
odd gaps, and an odd total length. The palindrome \(P\) is an
involution. Conjugating the inverse by \(S\) gives
\(K^{-1}P H^{-1}S\), so \(H\) may be taken even.

If \(G^2=I\), its trace is one. In fact, at \(z=1\) the even
arc specializes to \(I\), the odd arc to \(T\), and
\(G(1)=(B^6 S)(1)\). This reference matrix
\(G_0=B^6 S=B^3 S B^{-3}\) has trace one.
Use the [primitive axis constraint](fold-half-turn-trace.md) to
write \(G=I-xx^*J\) with \(x\) Laurent integral and \(x^*Jx=2\).
The reference axis \(x_0=B^3(1,-1,0)^{\mathsf T}\) specializes to
\((7,5,-6)^{\mathsf T}\). The two norm-two axes at \(z=1\)
differ by a sign, so \(|x_1(1)|=7,\ |x_2(1)|=5\).

Put \(M=K S H\). Since \(H^{-1}GH=P M\), we have
\(P M P=M^{-1}\). In particular \(\operatorname{tr}(M)\) is
reciprocal, since \(M\) preserves \(J\).
Set \(D_0=H K\). Its plane block has determinant \(-1\), so its
diagonal entries have the form \(d_0,-\overline{d_0}\) by the
inverse-adjugate identity. Since
\(\operatorname{tr}(M)=\operatorname{tr}(D_0 S)=-\overline{d_0}\),
the plane trace of \(D_0\) vanishes. Its characteristic polynomial
gives \(D_0^2=I\). The
[faithful even plane action](fold-three-reflection-gaps.md)
implies the same identity in the abstract vertex free product.
There \(H K\) has odd parity and is therefore conjugate to \(T\)
by the torsion theorem for free products. It follows that we can
write \(D_0=I-r r^*J\) with a primitive integral norm-two axis
\(r=(0,r_2,r_3)^{\mathsf T}\), by transporting the primitive axis
\((0,-\overline{q_0},1)^{\mathsf T}\) of \(T\).

Put \(s_0=(1,-1,0)^{\mathsf T}\). The reflection \(H P H^{-1}\)
reverses \(D_0 S\). Its negative axis \(v\) lies in the span of
\(s_0,r\). Indeed \(D_0 S y=y\) is equivalent to
\(S y=D_0 y\), which by independence of \(s_0,r\) is equivalent
to orthogonality to both. This fixed line is nondegenerate
over \(\mathbb Q(z)\) because the Hermitian form is anisotropic,
by positivity on an open arc of the unit circle near \(-1\).
The reversing reflection preserves the fixed line. If it
acted by \(-1\) there, it would commute with \(D_0 S\) by acting
as identity on the perpendicular plane. That would make
\(D_0 S=(D_0 S)^{-1}\), which is impossible because \(S r\)
does not belong to the line of \(r\). In fact \(r_2(1)=\pm2\),
so \(s_0^*Jr=-r_2\ne0\). Thus the reversing reflection fixes the
line and its negative axis lies in the asserted span.

Choose the norm-two integral axis \(v\) by transporting the axis
of \(T_h\) along the palindrome conjugator and \(H\).
Write \(v=\alpha s_0+\beta r\). Here \(\alpha=v_1\) lies in
\(R\), and \(\beta\in R\) because \(\beta r_2,\beta r_3\in R\)
and the two coordinates of \(r\) are coprime in the Laurent UFD.
Since \(P=W T_h W^{-1}\) with \(W=S T S T_b S\), directly
multiplying \(W(0,-z^h\overline{q_0},1)^{\mathsf T}\) gives
\[
 \alpha=-d\overline{q_0}(z^h+s).
\]
The first row of \(H\) fixes the first coordinate.
Write \(N(u)=u\bar u\), \(E=N(\alpha)\), \(F=N(\beta)\),
and \(L=N(x_1)\). The overlap from \(G e_2=H P e_1\) gives
\[
 -x_1\overline{x_2}=P_{11}=1-E .
\]

## Divisibility and degree

Since \(G=(I-vv^*J)(I-r r^*J)S\), its first diagonal entry is
\[
 G_{11}=E(1-N(r_2))+\alpha\bar\beta\,\overline{r_2}.
\]
The diagonal entry is reciprocal by \(JG=G^*J\), so
\(u=\bar\alpha\beta r_2\) is reciprocal. The norm of \(v\) gives
\(u=E+F-1\). Hence
\[
 L=2-2E-F+E N(r_2),\qquad
 E F N(r_2)=(E+F-1)^2 .
\]
Multiplication yields \(L F=(1-E)^2\). The overlap already gives
\(L N(x_2)=(1-E)^2\), and \(L(1)=49\), so \(F=N(x_2)\).
In particular \(F(1)=25\).

The identity \(F-1=u-E\) makes \(F-1\) divisible by
\(\bar\alpha\) and, by reciprocity, by \(\alpha\).
The identity \(L F=(1-E)^2\) gives the same divisibilities of
\(L-1\). The rest of the degree argument uses only
\(N(z^h+s)\), so it is unchanged under \(h\mapsto-h\).

First take \(h\ge2\). Write \(X=z+z^{-1}\) and
\(f=z^h+s\). The invariant Laurent subring is \(\mathbb Z[X]\).
The gcd of \(f,\bar f\) is \(\Phi_6\) if \(6\mid h\), and a
unit otherwise. Indeed a common zero satisfies
\(z^{2h}=1\) and \(s=-z^h\). The case \(z^h=-1\) would give
a primitive third root, which is impossible. The case
\(z^h=1\) gives a primitive sixth root, with the announced
condition. The gcd has only simple factors since it divides
\(z^{2h}-1\). Also \(f,\bar f\) are both coprime to \(d\) and
\(q_0\) by evaluation at primitive third roots and at \(-1\).

Let \(g=X-1\) if \(6\mid h\), and \(g=1\) otherwise.
The Laurent lcm of \(\alpha,\bar\alpha\) is associated to
\(d q_0 N(f)/g\).
A reciprocal Laurent polynomial divisible by \(q_0=1+z\)
is divisible by \(X+2=1-d\) in \(\mathbb Z[X]\), since its
value vanishes at \(X=-2\). The other factors are coprime
to \(q_0\). It follows that the reciprocal polynomials
\(F-1,L-1\) are divisible in \(\mathbb Z[X]\) by
\[
 D=d(1-d)N(f)/g,\qquad E=d g D.
\]
Here \(N(f)=X^2+1-X C_h(X)\), where
\(C_h=z^h+z^{-h}\) is monic of degree \(h\).
If \(\varepsilon=\deg g\) then
\(\deg D=h+3-\varepsilon\) and \(\deg E=h+4\).

Write \(F=1+D F_1,\ L=1+D L_1\).
Both quotients are nonzero, as shown by the values 25 and 49
at \(X=2\). The product identity gives
\(\deg F_1+\deg L_1=2+2\varepsilon\) and
\[
 F_1+L_1+2d g=D\big((d g)^2-F_1 L_1\big).
\]
The left side has degree at most \(2+2\varepsilon\), strictly
less than \(\deg D\) because \(h\ge2\) and
\(\varepsilon=1\) requires \(h\ge6\). It vanishes, as does
the factor on the right. Thus \(F_1=L_1=-d g\).
It would follow that \(F=L\), contrary to their values at 2.
This excludes every \(|h|\ge2\).

For \(|h|=1\), the overlap \(1-E=1-d^2+d^3\) is an irreducible
cubic in \(d\), by the rational root test at \(1,-1\).
A Laurent factorization with evaluations of absolute value
\(7,5\) would force a nonconstant reciprocal Laurent factor
for each prime. To see this, the reciprocal of an
irreducible factor has the same value at \(z=1\), and each
prime occurs just once in the value \(-35\) of the overlap.
Thus the prime-carrying factors are associated to their
reciprocals. Their ordinary polynomial representatives are
reciprocal with positive sign since their values at \(1\)
are nonzero. Both have even degree since the overlap is
nonzero at \(-1\). Centering their degrees gives nonconstant
factors in \(\mathbb Z[X]\), contrary to irreducibility.

## Zero phase difference

When \(h=0\), direct Laurent multiplication gives
\[
 P e_1=D_b V_5 e_1,\qquad
 D_b=\operatorname{diag}(1,z^b,1),\qquad V_5=B^5 S .
\]
This holds for every \(b\). Put \([j]=1+z+\cdots+z^{j-1}\)
and \(y_j=1-z^{1-j}[j]^2\). The radial column formula is
\[
 B^j e_1=(y_j,y_{j-1},z^{2-j}[j][j-1])^{\mathsf T}.
\]
It follows by the characteristic recurrence with roots
\(1,z,z^{-1}\) and the first three columns. Thus
\(P_{11}=y_6=-z^{-5}\Phi_5(z)\Phi_7(z)\), and
\[
 x_0=(z^{-3}[7],z^{-2}[5],-z^{-2}[6])^{\mathsf T}.
\]
The overlap and its specialization force \(x_1\) to be
associated to \(x_{0,1}\). Rescale \(x\) by a signed Laurent
monomial to make them equal. The overlap then makes the
second entries equal. From the norm-two identity we obtain
\(N(x_3)=N(x_{0,3})\). Since all irreducible factors of \([6]\)
are reciprocal, \(x_3=\eta z^k x_{0,3}\) for a sign \(\eta\)
and integer \(k\). With \(D_3=\operatorname{diag}(1,1,\eta z^k)\)
we have \(G=D_3 G_0 D_3^{-1}\).

Let \(w\) be the plane component of \(V_5 e_1\).
Since \(G e_2=H P e_1\) and \(G_0 e_2=V_5 e_1\),
the plane isometry \(D_3^{-1} H D_b\) fixes \(w\).
Its eigenvalue on the perpendicular line is its determinant
\(\nu\), a signed monomial. For
\(J_2=\operatorname{diag}(1,s)\) and \(Q=w^*J_2 w=1-y_6^2\),
the plane matrix is
\[
 \nu I+(1-\nu) w w^*J_2/Q.
\]
The polynomial \(2z^5-[6]^2\) has degree ten, constant
coefficient \(-1\), and value \(-34\) at 1. A product of
cyclotomic polynomials with that value would contain a
\(\Phi_{17^i}\), whose degree is at least sixteen. Thus it
has a nonzero root \(\rho\) that is not a root of unity.
Since \(1+y_6=z^{-5}(2z^5-[6]^2)\), we have \(Q(\rho)=0\).
The second plane coordinate of \(w\) is \(z^{-4}[6][5]\),
nonzero at both \(\rho,\rho^{-1}\), and \(s(\rho)\ne0\).
Clear the denominator in the second diagonal entry of the
plane matrix and evaluate at \(\rho\). Laurent integrality
gives \(\nu(\rho)=1\), which forces \(\nu=1\).

Therefore \(D_3^{-1} H D_b\) is identity on the plane, so
\(H\) is diagonal there. The stabilizer of the third coordinate
line in the vertex group is exactly \(\langle A\rangle\) by
[plane ping-pong](fold-three-reflection-gaps.md). The reduced
arc \(H\) contains at least two \(T\)'s separated by a nonzero
\(A\)-power, which rules out this stabilizer.

## Verification

The argument is a paper proof. The replay checks the symbolic
palindrome axis and columns, the product diagonal and norm identities,
the radial specialization, and the polynomial degrees and gcds in
a bounded calibration. The degree argument itself has no phase bound.

    python3 -B notes/fold-seven-gap-palindromic-five-connector/check.py
