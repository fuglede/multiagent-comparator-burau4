# Unit axis coordinates in the seven-gap three/two split

Consider seven odd gaps with two arbitrary arcs and five simple arcs
in a three/two split. Use integral Laurent phases and first-line
characters one, with no equality imposed on the outer phases of the
three-arc connector. The norm-two primitive negative axis and the
normalization are as in the [palindromic three-arc argument](fold-seven-gap-palindromic-three-connector.md#normalized-reflection-and-gram-constraint).
Set \(P=S T_{a_1}S T_{a_2}S T_{a_3}S\),
\(Q=S T_{c_1}S T_{c_2}S\), \(r=a_1-a_3\), and
\(c=c_1-c_2\). Use \(z=-t\), \(s=-z-z^{-1}\), \(d=s-1\), \(q_0=1+z\),
\(\Delta=1-d^2=s N(q_0)\). The first diagonal entries are
\(p=d^2-d\Delta z^r\) and \(q=\Delta z^c\). For an identity square
of \(G=H P K Q\), let \(a=x_1,b=(Qx)_1\) on the normalized integral
norm-two negative axis. Assume one of \(a,b\) is a signed monomial.
Then an identity square is impossible for every \(r,c\).

## Restrict the possible complement norms

If \(a\) is a unit, multiply the axis by its inverse. Thus \(a=1\)
and \(b=\overline{w}=q-\bar p\) for \(w=\bar q-p=a\bar b\).
The Gram decomposition of the palindromic three-arc argument
uses only \(u=Q^{-1} e_1=(\bar q,d,-d q_0 z^{-c_1})^{\mathsf T}\).
With \(g=1-N(q)=d^2(1+\Delta)\),
\(n=(0,s\bar u_3,-\bar u_2)^{\mathsf T}\), and \(\eta=\langle n,x\rangle\)
it gives
\[
N(\eta)=s(1-N(p)-N(q))=s d^2\Delta N(d+z^r).
\]
Expanding \(p,q\) gives
\(1-N(p)-N(q)=d^2\Delta(1+d^2+d(z^r+z^{-r}))\).
The polynomial \(d+z^r\) controls the possible factorizations of \(\eta\).

For \(r\ge1\), set \(f_r=z(d+z^r)=z^{r+1}-\Phi_3(z)\).
The reversal is taken in degree \(r+1\) for \(r\ge2\).
Any common nonzero root of \(f_r\) and its reversal satisfies
\(\alpha^{2r}=1\), since both \(\alpha^{r+1}=\Phi_3(\alpha)\) and
\(\alpha^{r-1}\Phi_3(\alpha)=1\) hold. Multiplying the two reciprocal
equations also shows the common divisor divides \(z^{2r}-1\), so
these common factors are simple. At a unit root of \(f_r\),
\(|1+2\cos\theta|=1\), yielding only \(z=-1,\mathrm i,-\mathrm i\).
The factors are \(\Phi_2\) for odd \(r\) and \(\Phi_4\) for \(4\mid r\).
For \(r=1\), \(f_1=-\Phi_2\) already.

For \(r\ge8\) the nonreciprocal part of \(f_r\) is irreducible by
an elementary norm-splitting argument. Multiply by \(z-1\) to get
\(F_r=z^{r+2}(1-z^{-1})+1-z^3\) of squared coefficient norm four.
If \(G\bar G=F_r\bar F_r\), normalize \(G\) to an ordinary polynomial
of degree \(N=r+2\) with both endpoint coefficients one. Split its
coefficients halfway as \(G=z^N a(z^{-1})+b(z)\). The low coefficients
of \(z^NG\bar G\) through degree four give
\(ab\equiv(1-z)(1-z^3)\pmod{z^5}\).
The two constant terms use weight two and the relation at degree one
forces exactly one coefficient minus one. Degree two forces both
zero. Degree three forces exactly one additional minus one. Degree
four gives coefficient one, forcing the two minus signs onto opposite
polynomials. This yields \((a,b)=(1-z,1-z^3)\) or swapped, because
both choices exhaust the weight. Consequently \(G\) equals \(F_r\)
or its reversal up to units, and a factorization with two nonreciprocal
factors would contradict this by reversing one factor. Such factors
cannot pair up reciprocally by the common divisor calculation.
For \(r\ge2\), \(f_r\) has constant coefficient minus one, leading
coefficient one, and value minus two at one. It is therefore
nonreciprocal and has at least one nonreciprocal factor.
For \(r=2,3,4,5,6,7\) remove the respective cyclotomic factors.
The residual polynomials are irreducible modulo the primes
\(3,2,2,2,3,2\), respectively, by direct distinct-degree factorization.
For negative \(r\) take Laurent conjugates, and \(d+z^0=s\).

Since \(s,d,q_0\) are reciprocal irreducibles up to Laurent units,
unique factorization makes \(\eta\) a signed monomial multiple of
one of
\[
s d q_0 z^{-c_1}(d+z^{-r}),\qquad s d q_0 z^{-c_1}(d+z^r).
\]
For \(r=0,\pm1\) these choices are associates.

## The Laurent pole selects one orientation

The projection formula
\(g x_2=d(b-q-\eta\bar q_0 z^{c_1})\) must be regular at the negative
real \(\alpha<-1\) with \(d(\alpha)=\sqrt2\). Here \(\Delta=-1\) and
\(b-q=-\bar p=-d(d+\alpha^{-r})\). Evaluating there gives
\(\epsilon\alpha^m(d+\alpha^{\pm r})=d+\alpha^{-r}\) for the sign and
monomial factor of \(\eta\). The target orientation therefore fixes
that factor to one. For \(|r|\ge2\) the other orientation is impossible.

Indeed put \(t=|\alpha|>d\), so \(d=t+t^{-1}-1\). For positive even
\(r\) the ratio \(|(d+\alpha^r)/(d+\alpha^{-r})|\), divided by \(t^r\),
is \((1+d t^{-r})/(d+t^{-r})\). This lies strictly between \(1/t\)
and one because it is greater than \(1/d\) and \(d>1\).
For odd \(r\ge3\) the factor is \((1-dt^{-r})/(d-t^{-r})\).
The upper bound one again follows from \(d>1\). Its lower bound
\(1/t\) follows from \(t-d>(td-1)t^{-r}\), using
\(t-d=(t-1)/t\), \(td-1=t(t-1)\), and \(r>2\).
Thus the ratio is strictly between consecutive powers of \(t\), and
negative \(r\) inverts it. No opposite orientation can satisfy the pole
condition. We get \(\eta=s d q_0 z^{-c_1}(d+z^{-r})\) in every case.

The Gram decomposition now gives
\(x=(1,-d,-q_0 z^{-c_1-r})^{\mathsf T}\), whose reflection matrix is
\(T_{c_1+r} S T_{c_1+r}\). The symbolic controls in `check_unit_axis.py`
verify this axis, both projections, and reversal identically in
all integer phases.

## Recover the original arcs

Since \(GQ^{-1}e_1=HPe_1\), put \(L=T_{c_1+r}^{-1}H\). It maps
\(Pe_1\) to \(P_0e_1\) for \(P_0=S T_{c_1+r}S T_{c_2}S T_{c_1}S\).
Their plane projections are \(z^{-a_3}A^{a_2}v\) and
\(z^{-c_1}A^{c_2}v\), where \(v=(\Delta,d q_0(d+z^{-r}))^{\mathsf T}\).
Thus \(A^{-c_2}L A^{a_2}\) preserves the projective line of \(v\).
This is equivalent by a vertex-group conjugation to preserving the
projective line of the plane projection of \(Pe_1\), which has trivial
stabilizer by the [simple connector lemma](fold-seven-gap-three-two-unit-axis/projective_stabilizer.md). Hence \(a_3=c_1\) from the
eigenvalue and \(a_2=c_2\) from the first-line character. We get
\(H=T_{c_1+r}\) and \(K=I\), contradicting reducedness.

If instead \(b\) is a unit, conjugate the inverse by \(Q\). The new
product \(K^{-1}P^{-1}H^{-1}Q^{-1}\) still has the three/two split
with the order of each connector reversed. Its negative axis \(Qx\)
has first coordinate a unit, so the same conclusion applies.

## Verification

The norm split, pole argument, and projective stabilizer are paper
proofs. The symbolic matrix identities, the small-gap factor degrees,
and the leading trace coefficient controls replay exactly outside
Lean. Run the checks from the repository root.

```sh
python3 -B notes/fold-seven-gap-three-two-unit-axis/check_axes.py
python3 -B notes/fold-seven-gap-three-two-unit-axis/check_irreducibility.py
python3 -B notes/fold-seven-gap-three-two-unit-axis/check_projective.py
```
