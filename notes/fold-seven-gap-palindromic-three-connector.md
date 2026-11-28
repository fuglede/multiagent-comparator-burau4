# Seven odd gaps with a palindromic three-arc connector

Consider a cyclically reduced odd reflection word with seven odd gaps.
Two arcs contain several reflections \(T\), and the other five contain
one each. Assume that the connectors between the two multiple-reflection
arcs contain three and two single-reflection arcs, respectively, and
that the first and last phases of the three-arc connector agree. The
middle phase and both phases of the two-arc connector can vary
independently. This stratum has no identity square with any interior
lengths or powers in the two multiple-reflection arcs.

## Normalized reflection and Gram constraint

Use the [odd-cycle normalization](fold-five-reflection-gaps.md) and a
common conjugation by \(\operatorname{diag}(z^k,z^k,1)\) so that all
arcs fix \(e_1\) and each phase is integral. The boundary conjugation
shifts the first two coordinates of the axis by opposite half-powers.
The common conjugation shifts both by a power with that same
fractional part. The combined shifts are integral and the third
coordinate is unchanged, so the normalized axis is Laurent integral.
Work in
\(\mathbb Z[z^{\pm1}]\) with Laurent inversion denoted by a bar. Put
\(s=-z-z^{-1}\), \(d=s-1\), \(q_0=1+z\), and
\(\Delta=1-d^2=sq_0\bar q_0\). Write \(A=\operatorname{diag}(z^{-1},z,1)\),
\(T_i=A^i T A^{-i}\), and \(J=\operatorname{diag}(1,1,s)\), where
\(T\) fixes \(e_1\) and has plane block
\(\left(\begin{smallmatrix}d&s\bar q_0\\q_0&-d\end{smallmatrix}\right)\).
The matrix \(S\) swaps the first two coordinates.

Write the product as \(G=H P K Q\), with the connectors
\[
 P=S T_{a_1} S T_{a_2} S T_{a_1} S,\qquad
 Q=S T_{c_1} S T_{c_2} S .
\]
The arcs \(H,K\) have opposite parity. The connector \(P\) is an
involution, and \(Q^{-1}\) is obtained by reversing its two phases.
Use \(c=c_1-c_2\) and set
\[
 p=P_{11}=d^2-d\Delta,\qquad q=Q_{11}=\Delta z^c,\qquad
 u=Q^{-1}e_1=(\bar q,d,-d q_0 z^{-c_1})^\mathsf T.
\]

If \(G^2=1\), [rank one and the primitive axis norm](fold-half-turn-trace.md)
give \(I-G=xx^*J\) with integral \(x\) and \(\langle x,x\rangle=2\),
where \(\langle y,x\rangle=y^*Jx\). Put \(a=x_1\), \(b=(Qx)_1\),
\(w=\bar q-p\), and \(N(f)=f\bar f\). Evaluating the rank-one identity
on \(u\) gives \(a\bar b=w\), since \(Gu=HPe_1\).
The Gram determinant of \(e_1,u\) is \(g=1-N(q)=d^2(1+\Delta)\).
Their orthogonal complement is spanned by
\(n=(0,s\bar u_3,-\bar u_2)^\mathsf T\) of norm \(sg\).
For \(\eta=\langle n,x\rangle\) the decomposition of \(x\) is
\[
 x=a e_1+\frac{b-qa}{g}(u-\bar q e_1)+\frac{\eta}{sg}n.
\]
Taking its norm and substituting \(a\bar b=w\) gives
\[
 N(\eta)=s\bigl(2-N(a)-N(b)-pq-\overline{pq}\bigr),\qquad
 g x_2=d\bigl(b-qa-\eta\bar q_0z^{c_1}\bigr).
\]
These identities use only the Gram matrix and therefore the norm
formula holds without the phase symmetry assumption on \(P\).

## The overlap forces a unit coordinate

Write \(F=\Delta-p=z^{-3}\Phi_7(z)\). The overlap is
\(w=F+\Delta(z^{-c}-1)\). For \(c=0\) it is irreducible up to
a Laurent unit, so \(a\) or \(b\) is a unit. For \(c>0\), it equals
\(z^{-2-c}(z^{c-1}\Phi_3\Phi_5-\Phi_2^2\Phi_4)\); for \(c<0\) use
Laurent inversion of the corresponding positive parameter.
The overlap is irreducible up to a unit for \(7\nmid c\). For
\(c\ne0\) divisible by seven its two irreducible factors up to units
are \(F\) and \(w/F\). The exact proof combines a prefix coefficient
certificate for large gaps and modular factor degrees for the
remaining gaps. [Overlap factorization](fold-seven-gap-palindromic-three-connector/factorization.md)
If both \(a,b\) are nonunits in this last case, their norms on the
unit circle are \(|F|^2\) and \(|w/F|^2\) in some order.

Let \(\zeta=\exp(4\pi i/7)\). Here \(s>0\), \(p=q=\Delta\),
and \(F=0\). At \(\zeta\) the quotient \(h=w/F\) satisfies
\[
 h(\zeta)=1-\frac{c\Delta(\zeta)}{\zeta F'(\zeta)},\qquad
 |\zeta F'(\zeta)|=\frac{7}{|\zeta-1|}.
\]
The first equality follows by differentiation of
\(w=F+\Delta(z^{-c}-1)\), and the second from the formula for \(F\).
The value \(\zeta F'(\zeta)\) is purely imaginary because \(F= \bar F\)
has real coefficients. Thus the proposed norm divided by \(s\)
at \(\zeta\) is
\[
 2-2\Delta^2-|h(\zeta)|^2
   =1-\Delta^2\left(2+\frac{c^2|\zeta-1|^2}{49}\right)<0.
\]
To see the strict inequality, let \(v=2\cos(4\pi/7)\).
It is in \((-1,0)\), is a root of \(v^3+v^2-2v-1\), and this
polynomial is strictly decreasing on \((-1,0)\) with negative value
at \(-2/5\). Hence \(d=-1-v\) is in \((-3/5,0)\) and
\(\Delta>16/25\). Also \(|\zeta-1|^2=2-v>2\) and \(|c|\ge7\).
This contradicts \(N(\eta)(\zeta)=|\eta(\zeta)|^2\ge0\).
Therefore one of \(a,b\) is a Laurent unit for every \(c\).

## The pole determines the axis

Multiply \(x\) by a signed Laurent monomial so that its unit coordinate
is one. The two possibilities for \((a,b)\) are
\((1,\bar w)\), \((w,1)\).
For either pair the Gram norm formula simplifies to
\[
 N(\eta)=s\bigl(1-N(p)-N(q)\bigr)
        =s d^2\Delta s^2=N(s^2 d q_0 z^{-c_1}).
\]
The last identity uses \(1-p^2-\Delta^2=d^2\Delta s^2\).
The factors of \(s,d,q_0\) are distinct reciprocal cyclotomic
irreducibles up to Laurent units. Every \(\eta\) with this norm
is therefore \(\epsilon z^m\eta_0\), where
\(\eta_0=s^2d q_0 z^{-c_1}\), \(\epsilon\in\{1,-1\}\), and \(m\in\mathbb Z\).

Choose \(z=\alpha<-1\) with \(d(\alpha)=\sqrt2\), so
\(\Delta=-1\), \(g=0\), \(p=sd\ne0\), and
\(\eta_0\bar q_0 z^{c_1}=-p\) at \(\alpha\).
For \((a,b)=(1,\bar w)\), \(b-qa=-p\).
For \((a,b)=(w,1)\), \(b-qa=g+pq\), which is
\(-p\alpha^c\) at \(\alpha\).
Since \(x_2\) is Laurent integral, the numerator in its formula
vanishes at \(\alpha\). Thus \(\epsilon\alpha^m=1\) or
\(\epsilon\alpha^m=\alpha^c\), respectively.
Because \(|\alpha|>1\), the result is \(\eta=\eta_0\) in the first
case and \(\eta=z^c\eta_0\) in the second.

The Gram decomposition then determines both axes exactly. The first
gives \(x=(1,-d,-q_0 z^{-c_1})^\mathsf T\) and
\(G=T_{c_1} S T_{c_1}\). The second gives
\(x=(w,d-q,-d q_0(z^{-c_1}+s z^{-c_2}))^\mathsf T\) and
\(Qx=(1,-d,-q_0 z^{-c_2})^\mathsf T\). The accompanying check
verifies both sets of identities as multivariate Laurent
polynomials, so the equalities hold for every specialization to
integer phases.

## Recover the arcs

Consider \(a=1\). Then \(H\) has odd parity. Otherwise at \(z=1\)
the arbitrary arcs would specialize to \(H=I,K=T\), giving
\(G=S(TS)^6\) and \(1-G_{11}=49\) at \(z=1\).
Indeed at \(z=1\), with \(B=TS\), one has \((B-I)^3=0\),
\((B-I)_{21}=-3\), and \(((B-I)^2)_{21}=-2\). Thus
\((SB^6)_{11}=-3\cdot6-2\binom62=-48\).
It contradicts \(N(a)=1\).

Set \(L=T_{c_1}^{-1}H\). Since \(Gu=HPe_1\), the first axis and
\(T_{c_1}G=S T_{c_1}\) give \(LPe_1=P_0e_1\), where
\(P_0=S T_{c_1} S T_{c_2} S T_{c_1} S\).
The plane projections of \(Pe_1,P_0e_1\) are
\(z^{-a_1}A^{a_2}v_0\) and \(z^{-c_1}A^{c_2}v_0\), respectively,
where \(v_0=(\Delta,dsq_0)^\mathsf T\) in plane coordinates.
Thus \(R=A^{-c_2} L A^{a_2}\) preserves the line of \(v_0\) with
eigenvalue \(\lambda=z^{a_1-c_1}\).
It is even, with plane determinant \(z^{a_2-c_2}\).
The squared norm of \(v_0\) is \(1-p^2\), so the orthogonal
line has eigenvalue \(\mu=z^{a_2-c_2}/\lambda\).
The first diagonal entry on the plane is
\[
 \mu+(\lambda-\mu)\frac{\Delta^2}{1-p^2}.
\]

The polynomial \(d^3+d^2-d+1=p+1\) has discriminant \(-44\), so
choose a nonreal root for \(d\). A corresponding nonzero value
of \(z\) has modulus different from one, since \(d\) is real on
the unit circle, and \(\Delta\ne0\) at that value.
Laurent regularity forces \(\lambda=\mu\) at this value, so their
exponents agree. Thus \(R\) is projectively trivial on the plane.
The [even plane ping-pong](fold-three-reflection-gaps.md) gives
\(R=1\) in the abstract vertex group. Its eigenvalue and
determinant now give \(a_1=c_1\) and \(a_2=c_2\), and then \(L=1\),
\(H=T_{c_1}\), and \(K=1\). This contradicts the reduced word
assumption on the arbitrary arcs.

For \(b=1\), the conjugated inverse \(QG^{-1}Q^{-1}\) is
\(K^{-1}P^{-1}H^{-1}Q^{-1}\) and has normalized negative axis \(Qx\).
Here \(P^{-1}=P\) and \(Q^{-1}\) has reversed phases. Its first
axis coordinate is one, so the preceding case gives the same
contradiction.

## Verification

The group recovery and pole arguments are paper proofs. The matrix
identities, truncated coefficient enumeration, and finite modular
factor certificates use exact arithmetic outside Lean. Run both
checks from the repository root.

```sh
python3 -B notes/fold-seven-gap-palindromic-three-connector/check_axes.py
python3 -B notes/fold-seven-gap-palindromic-three-connector/check_overlap.py
```
