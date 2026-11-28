# Two arbitrary arcs at seven odd gaps with equal simple phases

Suppose a cyclically reduced odd reflection word has seven odd gaps
around a chosen reflection \(T\). Five of the resulting arcs each
contain one \(T\), and the other two arcs each contain more than one.
Assume the five simple arcs have equal initial phases after the odd-cycle
line normalization. Such a word has no identity square, with any lengths
or interior powers for the two other arcs.

## Work in the normalized frame

Use \(z=-t\), \(s=-z-z^{-1}\), \(p=s-1\), \(q=1+z\), and
\(\Delta=1-p^2=sq\bar q\). The bar inverts \(z\). Set
\(A=\operatorname{diag}(z^{-1},z,1)\) and \(J=\operatorname{diag}(1,1,s)\).
The swap \(S\) exchanges the first two coordinates, and \(T\) fixes
the first coordinate with plane block
\(\left(\begin{smallmatrix}p&s\bar q\\q&-p\end{smallmatrix}\right)\).

The [odd-cycle normalization](fold-five-reflection-gaps.md) makes
all seven first-line characters one with a half-integral boundary
gauge whose values have the same fractional part. A common conjugation
by \(\operatorname{diag}(z^c,z^c,1)\) subtracts the common simple phase
by taking \(c\) to be its negative. All normalized phases are integral.
The five simple arcs now equal \(T\). The primitive negative axis of a
candidate involution has norm two by the [half-turn reduction](fold-half-turn-trace.md).
The boundary conjugation shifts the first two axis coordinates by
opposite half-power exponents with the same fractional part as the
common shift. Their combined shifts are integral and the third
coordinate is unchanged. Thus the normalized axis is integral Laurent.

Write \(G=H P K Q\), where \(H,K\) are the two remaining arcs,
\(B=TS\), \(P=SB^r\), and \(Q=SB^j\) with \(r+j=5\). Rotate between
the two choices of starting arc so \((r,j)\) is \((3,2)\), \((1,4)\),
or \((0,5)\). Both connectors are involutions since \(SBS=B^{-1}\).
The number of \(T\)'s in \(H\) and \(K\) has opposite parity,
since seven swaps and five simple copies of \(T\) contribute even
parity to the odd word. In the normalized frame \(H,K\) fix the
first coordinate and preserve the last two coordinates.

## Factor the two axis coordinates

Use the Hermitian pairing \(\langle y,x\rangle=y^*Jx\) and
write \(N(f)=f\bar f\) for a Laurent polynomial and \(N(x)=\langle
x,x\rangle\) for a vector. For a candidate involution let \(x\)
be its integral negative axis with \(N(x)=2\). Then \(I-G=xx^*J\).
Set \(u=Q^{-1}e_1=Qe_1\), \(P_{11}=P_1\), \(Q_{11}=Q_1\),
\(a=x_1\), \(b=(Qx)_1\), and \(w=Q_1-P_1\).
The diagonal entries \(P_1,Q_1\) are reciprocal by self-adjointness.
Since \(Gu=HPe_1\), pairing \((I-G)u\) with \(e_1\) gives
\(a\bar b=w\).

Put \(f=p^2+p-1\) and \(h=1+p-2p^2-p^3\). In Laurent form
\(f=z^{-2}\Phi_5(z)\) and \(h=z^{-3}\Phi_7(z)\), and
\(p=-z^{-1}\Phi_3(z)\). The connector entries and required factor
splits are in the table. The checker obtains the columns of \(Q\)
and first diagonals of \(P\) by matrix multiplication.

| \((r,j)\) | \(P_1\) | \(Q_1\) | \(w\) | \(u_3\) | Factor of \(a\) when \(H\) has odd parity |
| --- | --- | --- | --- | --- | --- |
| \((3,2)\) | \(pf\) | \(\Delta\) | \(h\) | \(-pq\) | \(1\) |
| \((1,4)\) | \(p\) | \(p(p+2)\Delta\) | \(ph\) | \(q(h-p)\) | \(p\) |
| \((0,5)\) | \(0\) | \(-fh\) | \(-fh\) | \(qp(p+2)f\) | \(f\) |

To check the factor splits, specialize at \(z=1\). All powers of \(A\)
become the identity there, and the two remaining arcs specialize to \(T,I\)
or \(I,T\) according to their parity. Thus \(G\) specializes to
\(SB^{j-r-1}\) for odd \(H\), and to \(SB^6\) for even \(H\). At
\(z=1\) the matrix \(B\) has \((B-I)^3=0\),
\((B-I)_{21}=-3\), and \(((B-I)^2)_{21}=-2\). It follows that
\((SB^k)_{11}(1)=-k(k+2)\) for every integer \(k\). Hence
\(|a(1)|=|j-r|\) for odd \(H\), and \(|a(1)|=7\) for even \(H\).
The factors of \(w\) in the table are distinct reciprocal irreducibles
up to signed monomials. Their absolute values at \(1\) distinguish
the available divisors. After multiplying \(x\) by a signed monomial,
\(a\) is the indicated factor for odd \(H\), or \(h\) for even \(H\).
In either case \(b=\overline{w/a}\) is now fixed.

## The remaining axis coordinate is rigid

The Gram determinant of the plane spanned by \(e_1,u\) is
\(g=1-Q_1^2\). In each row \(g\ne0\) as a Laurent polynomial.
The projection \(x_{\parallel}\) onto this plane is fixed by \(a,b\).
An orthogonal complement vector is
\(n=(0,s\bar u_3,-\bar u_2)^{\mathsf T}\), of norm \(sg\).
For \(\eta=\langle n,x\rangle\) the norm equation becomes
\[
 N(\eta)=s\left(2-N(a)-N(b)-2P_1Q_1\right).
\]
Indeed the norm of \(x_{\parallel}\) is
\((N(a)+N(b)-2Q_1w)/g\), and its complementary component has norm
\(N(\eta)/(sg)\). The exact Laurent identities give the following
representatives for the right hand side as \(N(\eta_0)\).

| \((r,j)\) | \(\eta_0\) |
| --- | --- |
| \((3,2)\) | \(s^2pq\) |
| \((1,4)\) | \(sqf\) |
| \((0,5)\) | \(sp(p+2)q\) |

Every factor of \(\eta_0\) up to a signed monomial is a reciprocal
irreducible. In addition to the factors above, \(s\), \(p+2\), and \(q\)
are units times \(\Phi_4(z)\), \(\Phi_6(z)\), and \(\Phi_2(z)\).
Since conjugation preserves the multiplicity of each such factor,
\(\eta\) is a signed monomial times \(\eta_0\).

The second axis coordinate satisfies
\[
 g x_2=(b-Q_1a)u_2+\eta\bar u_3.
\]
We choose a nonzero complex specialization \(z=\alpha\) with
\(|\alpha|\ne1\) and \(Q_1(\alpha)=-1\). At this value
\(\eta_0(\alpha)\ne0\) and \(\bar u_3(\alpha)\ne0\).

- For \((3,2)\), take \(p(\alpha)=\sqrt2\). There is a negative real
  root \(|\alpha|>1\) because \(p+1>2\). The factors of \(\eta_0\)
  and \(\bar u_3\) are nonzero there.
- For \((1,4)\), the polynomial \(p(p+2)(1-p^2)\) takes the value
  \(-1\) at some real \(p>1\), again giving \(\alpha<-1\).
  At such a value \(h=(-1-p)/p<0\), so \(h-p\ne0\), and
  \(f=p^2+p-1>0\). The remaining factors are nonzero.
- For \((0,5)\), the condition \(Q_1=-1\) is
  \(R(p)=p^5+3p^4-4p^2+2=0\). There are no nonnegative real roots.
  For \(0\le p\le1\), the identity \(R(p)=2-p^2(1-p)(p+2)^2\)
  gives \(R(p)\ge2-9(4/27)>0\), and for \(p\ge1\) it is at
  least \(2\). Descartes' rule applied to \(R(-p)\) gives at most
  three negative roots, so choose a nonreal root \(\beta\).
  The equation \(p(\alpha)=\beta\) has nonzero roots, neither of
  modulus one since \(p\) is real on the unit circle. Here \(fh=1\),
  and the nonreal \(p\) and \(\alpha\ne-1\) keep all other factors
  of \(\eta_0\) and \(\bar u_3\) nonzero.

Since \(g(\alpha)=0\), Laurent integrality of \(x_2\) fixes
\(\eta(\alpha)\) uniquely for each choice of \(a,b\). Two allowable
\(\eta\)'s differ by a signed monomial and have nonzero values at
\(\alpha\). As \(|\alpha|\ne1\), only the identity signed monomial
has value one there. Thus \(\eta\), the whole axis, and \(G\) itself
are uniquely determined by the parity of \(H\). The corresponding
integral involutions already exist as \(T P Q=SB^{j-r-1}\) and
\(P T Q=SB^6\). Both exponents are even, so their integral axes
are the transported axis of \(S\). The replay verifies the exact
axis and norm identities for all six connector and parity pairs.

## Recover the two arcs

The plane part \(v\) of \(Pe_1\) has no nontrivial exact-vector
stabilizer in \(\langle A,T\rangle\) among elements whose first-line
character is one. In fact, for any connector \(P=S\prod_i(K_iS)\)
with \(r\ge0\) simple arcs \(K_i=A^{a_i}TA^{-a_i}\), its specialization
at \(z=1\) is \(SB^r\). Thus \(N(v)(1)=1-r^2(r+2)^2\ne0\).
If a normalized vertex-group element \(L\) fixes \(v\), it preserves
its orthogonal line and has determinant \(\pm1\), so \(L^2=I\) on
the plane. Faithfulness of the even vertex subgroup on the plane
from the [plane ping-pong argument](fold-three-reflection-gaps.md)
then gives the abstract relation \(L^2=1\).

A nontrivial torsion element of \(\mathbb Z*C_2=\langle A,T\rangle\)
is conjugate to \(T\) by the free-product normal form. In that case
an integral Laurent conjugate of \(v\) lies on the fixed plane line
of \(T\), spanned by \((s,q)^{\mathsf T}\). Its multiplier is integral
Laurent because \(q=z+1\) and \(s(-1)=2\), so they share no
irreducible factor. The norm
of this primitive fixed vector is \(2s\). Taking values at \(z=1\)
would give \(1-r^2(r+2)^2=-4c^2\) for an integer \(c\). This is
impossible since a difference of two integer squares can be \(1\)
only when the squares are \(1,0\), and \(r(r+2)\) is zero or at
least three. Therefore the stabilizer is trivial.

The two determined involutions factor as \(H_0 P K_0 Q\) with
\((H_0,K_0)=(T,I)\) or \((I,T)\). Applying
\(H P K Q=H_0 P K_0 Q\) to \(Q^{-1}e_1\) gives
\(HPe_1=H_0Pe_1\). Hence \(H_0^{-1}H\) fixes the plane part of
\(Pe_1\) and has first-line character one. The stabilizer result
forces \(H=H_0\) and then \(K=K_0\). One of the required arcs
would be trivial, contradicting its reduced form containing \(T\).

This is a paper proof with exact Laurent arithmetic controls outside
Lean. Run the controls from the repository root.

```sh
python3 -B notes/fold-seven-gap-two-arcs-equal-phases/check.py
```
