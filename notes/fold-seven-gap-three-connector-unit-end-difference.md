# Seven odd gaps with adjacent outer phases in the three-arc connector

Take a cyclically reduced odd reflection word with seven odd gaps, five
single-reflection arcs and two multiple-reflection arcs. Suppose the two
connectors contain three and two single-reflection arcs, respectively.
If the outer phases of the three-arc connector differ by \(1\) or \(-1\),
the word has no identity square. The three other phase parameters and
the interiors of both multiple-reflection arcs are unrestricted.

## The axis norm

Use the [palindromic connector normalization and Gram identities](fold-seven-gap-palindromic-three-connector.md).
In particular \(s=-z-z^{-1}\), \(d=s-1\), \(q_0=1+z\),
\(\Delta=1-d^2=sq_0\bar q_0\), and \(\bar z=z^{-1}\).
With \(T_i=A^i T A^{-i}\), write \(G=HPKQ\) for
\[
 P=S T_{a_1}S T_{a_2}S T_{a_3}S,\qquad
 Q=S T_{c_1}S T_{c_2}S .
\]
Put \(r=a_1-a_3=\pm1\) and \(c=c_1-c_2\). Their first diagonals are
\[
 p=d^2-d\Delta z^r,\qquad q=\Delta z^c,\qquad
 u=Q^{-1}e_1=(\bar q,d,-d q_0 z^{-c_1})^\mathsf T .
\]
If \(G^2=1\), its integral norm-two axis \(x\) gives
\(I-G=xx^*J\). Set \(a=x_1\), \(b=(Qx)_1\), \(w=\bar q-p\),
\(g=1-N(q)\), \(n=(0,s\bar u_3,-\bar u_2)^\mathsf T\), and
\(\eta=\langle n,x\rangle\), where \(N(f)=f\bar f\).
The rank-one equation and Gram decomposition give
\[
 a\bar b=w,\quad
 N(\eta)=s(2-N(a)-N(b)-pq-\overline{pq}),\quad
 g x_2=d(b-qa-\eta\bar q_0 z^{c_1}).
\]
Since \(\eta\) is divisible by \(s\), the expression
\[
 \frac{2-N(a)-N(b)-pq-\overline{pq}}s
\]
must be the norm of an integral Laurent polynomial.

## Irreducible overlap apart from one splitting

It suffices to analyze \(r=1\), since Laurent inversion simultaneously
reverses \(r\) and \(c\). Write
\[
 C=1+2z+4z^2+4z^3+3z^4+z^5,\qquad
 D=1+2z+2z^2+2z^3+z^4.
\]
Here \(p=-z^{-1}C\) and \(\Delta=-z^{-2}D\). For \(c\ge0\),
\(w\) is a Laurent unit times \(z^{c+1}C-D\). For \(c\le-2\),
after Laurent inversion it is a Laurent unit times
\(z^{-c-2}C^\vee-D\), where \(C^\vee=z^5\bar C\).

First, \(w\) has no reciprocal irreducible factor. Any common root of
\(w,\bar w\) satisfies \(N(p)=\Delta^2\), equivalent to
\[
 H(d)=d^5+d^4-d^3-3d^2+1=0.
\]
The monic polynomial \(H\) is irreducible over the rationals. Its
only possible integer roots \(\pm1\) fail. In a monic quadratic times
monic cubic factorization
\((d^2+u d+v)(d^3+b d^2+k d+v)\), the constants must be
\(v=\pm1\). The coefficients of degrees \(1,4,3\) force
\(k=-u\), \(b=1-u\), and \(u^2=v+1\). This leaves \(u=0,v=-1\),
whose coefficient of degree \(2\) is \(-2\) instead of \(-3\).

A real root \(\beta\) of \(H\) lies in \((1.267,1.269)\). At that
value of \(d\), the two possible \(z\) are \(-t,-t^{-1}\) for
\(t\in(1.66,1.68)\), using \(t+t^{-1}=1+\beta\).
At \(z=-t\),
\[
 \frac p\Delta=-\frac{\beta^2}{\beta^2-1}+\beta t,
 \qquad t^{-2}<|p/\Delta|<t^{-1}.
\]
The rational bounds in the checker verify these strict inequalities.
Because \(N(p)=\Delta^2\), the value of \(p/\Delta\) at \(-t^{-1}\)
is the reciprocal of its value at \(-t\). Neither value can equal
\(z^{-c}\) for an integer \(c\). If a common root of \(w,\bar w\)
existed, an embedding of its number field sending \(d\) to
\(\beta\) would have to send it to one of these two \(z\)'s.
This gives the contradiction.

For large \(|c|\), multiply \(z^n C-D\) or \(z^n C^\vee-D\) by
\((z-1)^2\). Each result has the form \(F=z^N\bar U+V\), with
\(N=n+7\), \(U\) the reversed \((z-1)^2 C\) or \((z-1)^2 C^\vee\),
and \(V=-(z-1)^2D\). Both have constant coefficients
\(U(0)=1,V(0)=-1\). The coefficient square sum of \(F\) is 14
when \(N\ge41\). We use the norm trick from the
[palindromic factorization](fold-seven-gap-palindromic-three-connector/factorization.md).

Let \(m=\lfloor(N+1)/2\rfloor\), and split any polynomial \(Y\)
with \(N(Y)=N(F)\) and \(Y(0)\ne0\) into \(z^N\bar A+B\) and,
for even \(N\), a middle term \(\gamma z^m\). Both \(A,B\) have
degree below \(m\). The top Laurent coefficient of the norm
forces degree \(N\) and constants \(A(0)=1,B(0)=-1\) after an
overall sign. The first \(m\) coefficients of \(z^N N(Y)\)
are the first \(m\) coefficients of \(AB\). Thus
\(AB\equiv UV\bmod z^m\), and the combined coefficient
square sum of \(A,B\) is at most 14.

For each \(U\) the exact prefix replay at \(m=21\) finds ten
pairs with \(AB=UV\). Their square sums are 12 or 14, and
only \((U,V)\) and \((-V,-U)\) have combined norm
\(N(A)+N(B)=N(U)+N(V)\). The four pairs of square sum 12
have degrees at most 9, and \(1\le\ell\le4\) for
\(\ell=\operatorname{ord}_z(A+B)\). All other prefixes
have the form
\[
 A=A_0+\epsilon z^u,\qquad B=B_0+\epsilon z^u,\qquad
 m-\ell\le u<m,\quad \ell=\operatorname{ord}_z(A_0+B_0),
\]
where \(A_0B_0=UV\), their square sum is 12,
and \(\epsilon=\pm1\). This description persists when extending
the prefixes: weight-14 pairs can only add zero coefficients, while
a weight-12 exact pair can only add two equal signed coefficients
or two zeros. For a pair with two added terms, its product differs
from \(UV\) first at exponent \(u+\ell\), so the prefix condition
keeps the stated bound.

In the exact-product case a middle term with square 2 would be
required for square sum 12, which is impossible. Hence the square
sum is 14, the middle term vanishes, and comparing the combined
norm gives only \(Y=\pm F\) or its signed reversal.
In the two-added-terms case, put \(E=z^u+z^{N-u}\) and
\(Y_0=z^N\bar A_0+B_0\), so \(Y=Y_0+\epsilon E\). Its norm's
mixed term has a nonzero coefficient at \(N-u-\ell\), from
the top term of \(E(\bar A_0+\bar B_0)\). Here
\(m-4\le N-u-\ell\le m+3\). For \(m\ge21\) this exponent is
above 9 and below \(N-13\), so no term of \(N(Y_0)\) or \(N(F)\)
can cancel it. Their combined norms have degree at most 9
and their high coefficients start at \(N-13\) since
\(\deg(UV)=13\). The norm \(N(E)\) has degree at most 8
and also cannot cancel it. Thus this case gives no \(Y\).

If \(F=F_1F_2\) were a product of two nonreciprocal factors,
replacing \(F_2\) by its reversal would preserve the norm
and produce one of these four \(Y\)'s, forcing one
factor to be reciprocal by cancellation. Since \(w\) has no
reciprocal irreducible factor, this proves its irreducibility
up to Laurent units for \(c\ge33\) and \(c\le-36\).

The replay intersects modular factor-degree sets for the 68 remaining
values \(-35\le c\le32\), using only square-free reductions that
preserve degree. All intersections are empty except \(c=-7\), whose
only possible proper factor degree is five. The overlap there, up
to a unit, factors as
\[
 (-1-z-z^2+z^4+z^5)(1+z+2z^2+z^3+z^4+z^5).
\]
If both \(a,b\) are nonunits, their norms must be the norms of
these two quintics in either order. The required norm
\((2-N(a)-N(b)-pq-\overline{pq})/s\) at \(z=\exp(i\pi/6)\)
then equals \(-32-18\sqrt3\), checked by a recurrence in
\(\mathbb Z[\sqrt3]\). A norm is nonnegative on the unit
circle, so this is impossible. Thus for every \(r=\pm1\)
and every \(c\), at least one of \(a,b\) is a unit.

## A unit coordinate forces a trivial arc

For a unit \(a\), rescale \(x\) by a signed monomial so \(a=1\).
Then \(b=q-\bar p\), and the norm formula simplifies to
\[
 N(\eta)=s(1-N(p)-N(q))=s d^2\Delta N(q_0)=N(\eta_0),
 \qquad \eta_0=s d q_0^2 z^{-c_1}.
\]
Every factor of \(\eta_0\) up to units is reciprocal cyclotomic,
so \(\eta=\epsilon z^j\eta_0\). At the negative real
\(\alpha<-1\) with \(d(\alpha)=\sqrt2\), we have \(g=0\),
\(\Delta=-1\), and \(\eta_0\bar q_0z^{c_1}=-d(1+\alpha)\).
The numerator of \(x_2\) must vanish, giving
\[
 \epsilon\alpha^j=\frac{\sqrt2+\alpha^{-r}}{1+\alpha}
 =\begin{cases}-1&r=1,\\ -\alpha^{-1}&r=-1.\end{cases}
\]
The value fixes the monomial uniquely. The Gram decomposition then
gives \(x=(1,-d,-q_0 z^{-c_1-r})^\mathsf T\) and
\(G=T_{c_1+r}S T_{c_1+r}\). The symbolic axis replay verifies
the pairings for this \(x\) and the reflection identity.

The arc \(H\) is odd: otherwise at \(z=1\), \(G=S(TS)^6\)
and \(N(a)(1)=49\), as in the palindromic case.
Set \(L=T_{c_1+r}^{-1}H\) and \(P_0=S T_{c_1+r} Q^{-1}\).
The equality \(Gu=HPe_1\) gives \(LPe_1=P_0e_1\). The plane
vectors here are \(z^{-a_3} A^{a_2}v\) and \(z^{-c_1} A^{c_2}v\),
where \(v=(\Delta,d q_0(d+z^{-r}))^\mathsf T\).
Thus the even element \(R=A^{-c_2}L A^{a_2}\) preserves the line
of \(v\) with eigenvalue \(\lambda=z^{a_3-c_1}\), and its
orthogonal line with eigenvalue \(\mu=z^{a_2-c_2}/\lambda\).
Its first plane diagonal is
\[
 \mu+(\lambda-\mu)\frac{\Delta^2}{1-N(p)},\qquad
 1-N(p)=\Delta(1-d^3).
\]
Specialize \(d\) to a nonreal cube root of one. The corresponding
nonzero \(z\) has modulus different from one, the denominator
vanishes and \(\Delta\) does not. Laurent regularity forces
\(\lambda=\mu\) there, so their exponents agree. By the
[even plane ping-pong](fold-three-reflection-gaps.md) the resulting
projectively trivial \(R\) is the identity. Its eigenvalue and
determinant give \(a_3=c_1,a_2=c_2\), hence \(P=P_0\),
\(H=T_{c_1+r}\), and \(K=1\), a contradiction.

If \(b\) is a unit, use \(QG^{-1}Q^{-1}=K^{-1}P^{-1}H^{-1}Q^{-1}\).
Its axis is \(Qx\), the long connector has reversed phases with
difference \(-r\), and its first coordinate is a unit. The first
case applies.

## Exact checks

Run from the repository root.

```sh
python3 -B notes/fold-seven-gap-three-connector-unit-end-difference/check_axes.py
python3 -B notes/fold-seven-gap-three-connector-unit-end-difference/check_overlap.py
```

This is a paper proof with exact symbolic and finite arithmetic
checks outside Lean.
