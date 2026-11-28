# Exact finite identity-square test at a fixed pair of connector differences

Normalize the first-line characters as usual and use the common
phase shift to set \(c_1=0\), so \(c_2=-c\).
Fix \(r=a_1-a_3\) and \(c=c_1-c_2\).
Two simple phases \(a_2,a_3\) remain unspecified. The following
test is finite even with those phases and both arbitrary arc
interiors unrestricted. The origin is already excluded, so
take \((r,c)\ne(0,0)\).

## Finite axes

Let \(p=d^2-d\Delta z^r\), \(q=\Delta z^c\), \(w=\bar q-p\),
\(u=(\bar q,d,-d q_0)^{\mathsf T}=Q^{-1}e_1\), and
\(g=d^2(2-d^2)\). With \(v\) the negative norm-two axis of
\(G\), set \(a=v_1,b=(Qv)_1\), and
\(\eta=\langle n,v\rangle\) where \(n=(0,s\bar u_3,-\bar u_2)\).
As before
\[
 a\bar b=w,\qquad N(\eta)=s(2-N(a)-N(b)-pq-\overline{pq}),
 \qquad g v_2=d(b-qa-\eta\bar q_0).
\]
Choose \(a\) among the finitely many Laurent divisors of \(w\)
up to signed monomials, rescaling the integral axis by one
allowed unit. This fixes \(b\). For each choice,
\(N(\eta)\) is fixed, and its integral Laurent norm factors
are finite up to signed monomials when it is nonzero.

At the negative real \(\alpha=-t<-1\) with \(d(\alpha)=\sqrt2\),
the equation \(2-d^2=0\) has irreducible Laurent quartic factor
\(z^4+2z^3+z^2+2z+1\). Indeed over \(\mathbb Q(\sqrt2)\)
the equation for \(z\) is quadratic with discriminant
\(-1+2\sqrt2\), of norm \(-7\) to \(\mathbb Q\), so the
discriminant cannot be a square. The quartic is reciprocal,
and \(\alpha\mapsto\alpha^{-1}\) is a field automorphism.

In any candidate, \(\eta(\alpha)\ne0\). Otherwise the pole
condition would give \(b=qa\) in this quartic field. The overlap
then gives \(N(a)=w/\bar q=1+p\alpha^c\), using
\(q=-\alpha^c\) and \(p=2+\sqrt2\alpha^r\).
Since \(N(a)\) is fixed by inversion of \(\alpha\), this would
require
\[
 2(\alpha^c-\alpha^{-c})
 +\sqrt2(\alpha^{r+c}-\alpha^{-r-c})=0.
\]
If one exponent vanishes then both vanish. Otherwise the two
magnitudes \(D(j)=t^j-t^{-j}\), \(j\ge1\), have ratio one
when their exponents have equal absolute value. With unequal
absolute values their larger-to-smaller ratio is strictly
greater than \(t\): for \(j>k\),
\(D(j)/D(k)=t^{j-k}(1-t^{-2j})/(1-t^{-2k})>t\).
Here \(t>\sqrt2\), since \(\sqrt2=t+t^{-1}-1<t\).
The required ratio \(\sqrt2\) is impossible. This leaves only
\(r=c=0\), excluded by assumption.

Thus discard zero complementary norms. For each nonzero norm
factor representative \(\eta_0\), test
\(\epsilon\alpha^m=(b-qa)/(\eta_0\bar q_0)\) at \(\alpha\),
rejecting a vanishing denominator. This determines at most one
signed monomial. The power test is finite in an algebraic
number field. At an embedding with \(|\alpha|>1\), isolate
a positive lower bound for \(|\alpha|\) above one and upper
and positive lower bounds for the modulus of the nonzero target.
They give a finite interval of possible \(m\), and equality
is checked by exact number-field arithmetic. The same argument
works for complex nonunit \(\alpha\) after choosing a reciprocal
embedding or using the inverted base. Recover \(v\) from the
Gram decomposition, test Laurent integrality and its norm, and
construct \(G=I-vv^*J\). The candidate list is finite.

## Recover the simple phases and the two arcs

Let \(v'\) be the plane projection of \(GQ^{-1}e_1\), and put
\(v_0=(\Delta,d q_0(d+z^{-r}))^{\mathsf T}\).
By connector multiplication the plane projection of \(Pe_1\) is
\(z^{-a_3}A^{a_2}v_0\), where on the plane \(A=\operatorname{diag}(z,1)\).
For \(j(v)=(s\overline{v_2},-\overline{v_1})^{\mathsf T}\), the
two columns \(v,j(v)\) are orthogonal with determinant \(-N(v)\).
A plane isometry \(B\) satisfies \(B j(v)=\det(B) j(Bv)\),
by the determinant of those orthogonal bases.

Write \(\epsilon=\det H\in\{1,-1\}\) and \(L=H A^{a_2}\).
The image equation \(L v_0=z^{a_3}v'\) then gives
\[
 L=z^{a_3}(M_0+\epsilon z^k M_1),\quad k=a_2-2a_3,
 \quad M_0=[v',0]U^{-1},\quad M_1=[0,j(v')]U^{-1},\quad
 U=[v_0,j(v_0)].
\]
The denominator is
\[
 N(v_0)=1-N(p)=\Delta V_r,\qquad
 V_r=1+d^4+d^3(z^r+z^{-r}).
\]
The reciprocal Laurent polynomial \(V_r\) has extreme
coefficients of magnitude one. For \(|r|\ge2\) the outer
term is \(d^3 z^{|r|}\), for \(|r|=1\) it is \(1-d^3\),
and the case \(r=0\) is immediate. At \(z=1\) its value is 28.
If it had only unit-circle roots, Kronecker's theorem would
make it a product of cyclotomic polynomials up to a unit.
The factor 7 in its value would require a factor \(\Phi_{7^j}\).
At the primitive conjugate of order \(7^j\) nearest \(-1\),
\(\Delta>0\) and \(V_r=\Delta+d^2|d+z^r|^2>0\), so no such
factor occurs. Thus some algebraic root \(\beta\) has
\(|\beta|\ne1\). At \(\beta\) and \(\beta^{-1}\), \(\Delta\ne0\)
and \(s\ne0\).

If \(v'\) vanished at either of these roots, no Laurent
invertible \(L\) could send \(v_0\) to its claimed image.
Otherwise each of the numerators of \(M_0,M_1\), over their
common determinant denominator, has some nonzero entry at
\(\beta\). Indeed both adjugate rows of \(U\) are nonzero there,
and both \(v'\) and \(j(v')\) are nonzero there.
Take one nonzero entry of the second numerator. Its pole
condition fixes \(\epsilon\beta^k\) by the corresponding entry
of the first numerator. Use the finite power test again for
each determinant choice. Test the resulting
\(M=M_0+\epsilon z^kM_1\) for Laurent integrality, including
the other entries and higher pole orders.

Then \(H=z^{a_3}M A^{-2a_3-k}\) on the plane.
Its lower-right entry is \(z^{a_3}M_{22}\). A reduced arc
with \(n\ge1\) copies of \(T\) and nonzero interior powers
\(m_1,\ldots,m_{n-1}\) has upper and lower Laurent degrees of
that entry
\[
 n+\sum_{m_i>0}m_i,\qquad -n+\sum_{m_i<0}m_i .
\]
Indeed at each nonzero internal power a unique coordinate
maximizes (or minimizes) the degree. All entries of \(T\)
have upper degree one, and the lower row-column offsets
telescope. The two exterior \(A\)-powers do not affect the
lower-right entry at all. These formulas bound
\(2n+\sum_i|m_i|\) by the span of \(M_{22}\) (in fact equality).
They give a finite list of interiors; \(M_{22}=0\) would
immediately reject a nonsimple arc. For each list element, its
upper degree determines \(a_3\), and hence \(a_2\).
The first-line character fixes the sum of the exterior powers.
The upper degree of the upper-right plane entry determines the
left exterior power (the right exterior power leaves that
column fixed). This entry is nonzero by the same extreme path
argument. Check the resulting word against \(H\) exactly.

Recover \(K=P^{-1}H^{-1}GQ^{-1}\). Check its integral block form
and first-line character, and use that same lower-right span
test to decide whether it is an arc in \(\langle A,T\rangle\)
with at least two \(T\)'s. For both \(H,K\) require nonzero
internal powers and at least two copies of \(T\). There are
now only finitely many exact tests for the original fixed
pair, with no interior or other phase bound assumed.

Any successful result is an actual odd cyclically reduced
reflection word: exterior powers combine across each swap
to an odd nonempty alternating gap and internal powers give
nonempty even gaps. Conversely every candidate identity square
satisfies all these tests by construction. The reflection
decoder can turn a successful word into a kernel candidate
for the main unfaithful theorem.
