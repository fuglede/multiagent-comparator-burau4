# Equal phases in the two-arc connector at seven odd gaps

Take a cyclically reduced odd reflection word with seven odd gaps,
two multiple-reflection arcs, and connectors of three and two simple
arcs. Write \(r=a_1-a_3\) for the outer phase difference in the
three-arc connector and \(c=c_1-c_2\) for the phase difference in
the two-arc connector after integral character-one normalization.
If \(c=0\), no identity square is possible for any \(r\), any
other phases, or either arc's length and interior powers.
[Normalization](fold-seven-gap-palindromic-three-connector.md)

## The overlap and reciprocal factors

Use \(s=-z-z^{-1}\), \(d=s-1\), \(q_0=1+z\), and
\(\Delta=1-d^2=sN(q_0)\), where \(N(f)=f\bar f\) and
the bar is Laurent inversion. Put
\(p=P_{11}=d^2-d\Delta z^r\) and \(q=Q_{11}=\Delta\).
The transported norm-two axis coordinates \(a,b\) satisfy
\[
 a\bar b=w=\bar q-p,\qquad
 N(f)=\frac{2-N(a)-N(b)-p q-\overline{p q}}{s}
\]
for some Laurent integral \(f\). Here \(f\) is the Gram
complement coordinate divided by \(s\), which is Laurent
integral. The unit-axis criterion excludes every case with
a Laurent unit \(a\) or \(b\), independently of \(r,c\).
[Gram identities](fold-seven-gap-palindromic-three-connector.md#normalized-reflection-and-gram-constraint)
[Unit-axis criterion](fold-seven-gap-three-two-unit-axis.md)

Put \(A=d\Delta\), \(B=1-2d^2\), and \(F=z^{-3}\Phi_7(z)\).
Then \(w=B+A z^r=F+A(z^r-1)\). For \(r=0\), the overlap
\(F\) is irreducible and forces a unit coordinate. Laurent
inversion permits \(r>0\) in the norm and factor analysis.

The reciprocal Laurent polynomials \(A,B\) have no common
nonzero root because \(d=0\) gives \(B=1\), whereas
\(\Delta=0\) gives \(B=-1\). Subtracting the formulas for
\(w,\bar w\) shows that any common root of them satisfies
\(z^{2r}=1\). When \(z^r=1\), the root is primitive seventh.
When \(z^r=-1\), the root would satisfy
\(f_-(d)=1-2d^2-d(1-d^2)=0\). Put
\(f_+(d)=1-2d^2+d(1-d^2)\). The identity
\(f_+(d(z))=z^{-3}\Phi_7(z)\) identifies \(f_+\) up to sign
as the minimal cubic of \(d(\zeta_7)\). The real trace
\(\zeta_7+\zeta_7^{-1}\) has degree three because
\(\mathbb Q(\zeta_7)\) has degree six and is quadratic over
its real trace field. Therefore \(f_-(d)=f_+(-d)\) is also
irreducible, with a real conjugate \(1+2\cos(2\pi/7)>2\).
Every conjugate of \(d(z)\) for a root of unity \(z\) lies
in \([-3,1]\), contradiction.

Thus the only reciprocal irreducible factor of \(w\)
is \(\Phi_7\), occurring for \(7\mid r\). Its multiplicity
is one, since the difference \(A(z^r-z^{-r})\) has a simple
zero there and \(\Phi_7\) divides both \(w,\bar w\).
The same common-root argument prohibits opposite
reciprocal pairs of nonreciprocal factors.

## The seventh factor cannot be an axis coordinate

If a coordinate is associated to \(F\), then \(7\mid r\)
and the other coordinate is associated up to conjugation
to \(w/F\). At \(\zeta=\exp(4\pi i/7)\), write
\(h=w/F\). Differentiation gives
\[
 h(\zeta)=1+\frac{r d(\zeta)\Delta(\zeta)}{\zeta F'(\zeta)},
 \qquad |\zeta F'(\zeta)|=\frac7{|\zeta-1|}.
\]
Since \(F\) is reciprocal, \(\zeta F'(\zeta)\) is purely
imaginary. At this root \(p=q=\Delta\), and the numerator
of the Gram norm is
\[
 1-\Delta^2\left(2+\frac{r^2 d^2|\zeta-1|^2}{49}\right).
\]
The trace \(v=2\cos(4\pi/7)\) is the root in \((-1,0)\) of
\(v^3+v^2-2v-1\). The cubic decreases on \((-1,0)\)
and has opposite signs at \(-4/7,-3/7\). Thus \(s=-v>0\),
\(|d|>3/7\), \(\Delta>33/49\), and \(|\zeta-1|^2=2-v>2\).
With \(r\ge7\) the subtracted quantity is greater than
\((33/49)^2(2+2(3/7)^2)>1\). This would give a negative
Laurent norm on the unit circle.

## The large differences

For \(r\ge14\), multiply \(w\) by \((z-1)^2\) and
a Laurent monomial to obtain the ordinary representative
\[
 C=z^n\bar U+V,\qquad n=r+7,
\]
whose ascending coefficient lists are
\[
 U=(1,1,0,-1,-2,-1,0,1,1),\qquad
 V=(-2,0,1,2,1,0,-2).
\]
The blocks are disjoint and their total coefficient
square sum is 24. Suppose \(N(Y)=N(C)\). Translate
\(Y\) so its lowest exponent is zero. Its degree is \(n\)
and the outer norm coefficient is \(-2\), forcing endpoint
absolute values \(1,2\). By reversing and changing sign,
assume its leading coefficient is 1 and its constant
coefficient is \(-2\).

Let \(L,R\) be the reversed high prefix and low prefix
of \(Y\), each of length eleven. These prefixes are
disjoint since \(n\ge21\). The first eleven coefficients
of \(z^n N(Y)\) are exactly those of \(LR\), so
\(LR\equiv UV\pmod{z^{11}}\), with \(L(0)=1\), \(R(0)=-2\)
and square sum at most 24. The replay enumerates the
pairs coefficient by coefficient. If the next coefficient
of \(L\) is \(x\), the next coefficient of \(R\) equals
the product residual plus \(2x\). The constants consume
weight five, so \(|x|\le4\). At length eleven the sole
pair is \((U,V)\), consuming all weight. Therefore \(Y\)
equals \(C\) after the allowed sign, reversal and monomial
changes.

If \(w\) had two nonreciprocal irreducible factors,
partition them into two nonreciprocal factors of \(C\).
There are no opposite reciprocal pairs. Reversing one
part preserves the norm while producing a polynomial
different from \(C\) and its reversal up to units,
contradiction. Thus \(w\) has only one nonreciprocal
irreducible factor. The reciprocal-factor classification
then forces one of the two coordinates to be a unit
or associated to \(\Phi_7\), both excluded.

## The finite differences

For \(1\le r\le13\) the monic polynomial representative is
\[
 z^{r-1}(1+3z+5z^2+6z^3+5z^4+3z^5+z^6)
     -2-4z-5z^2-4z^3-2z^4 .
\]
The exact modular degree checks prove irreducibility
except at \(r=3,7\). At \(r=7\), the quotient by
\(\Phi_7\) is irreducible, so the seventh-factor condition
settles this case. At \(r=3\) the overlap factors as
\[
 (2+2z+2z^2+z^3)(-1-z+z^3+z^4+z^5),
\]
with both factors irreducible. In a nonunit split the
coordinate norms are those of these factors in either
order. At \(z=-e^{iu}\), they are
\(1+A_2u^2+O(u^4)\), \(1+B_2u^2+O(u^4)\), with
\(A_2 B_2=4(-8)\). Using \(N(a)N(b)=N(w)\), rewrite the
Gram norm as
\[
 N(f)=d^2N(q_0)N(d+z^r)+\frac{(N(a)-1)(N(b)-1)}s .
\]
For odd \(r\) its \(u^4\) coefficient is \(r^2+A_2B_2/2\)
and the lower coefficients vanish. At \(r=3\) this
coefficient is \(-7\), which would make the Laurent
norm negative near \(z=-1\).

From the repository root run

    python3 -B notes/fold-seven-gap-three-two-c-zero/check.py

The replay checks the exact prefixes, factor degrees,
identities and the local coefficient. The factor reduction
and positivity arguments are paper deductions. The replay
is exact external arithmetic.
