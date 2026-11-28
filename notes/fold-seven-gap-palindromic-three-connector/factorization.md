# Exact factorization of the phase overlap

Use the positive gap \(c=c_1-c_2\). A negative gap replaces the
Laurent overlap by its reciprocal. At gap zero the overlap is the
reciprocal Laurent multiple \(z^{-3}\Phi_7(z)\), which is irreducible
up to a monomial. For \(c\ge1\), the overlap is a Laurent unit times
\[
W_c=z^{c-1}A_0-B_0,\qquad A_0=\Phi_3\Phi_5,\quad B_0=\Phi_2^2\Phi_4.
\]
Its only possible cyclotomic factor is \(\Phi_7\), with multiplicity one
and occurring exactly for \(7\mid c\). The rest is irreducible after
removing factors of \(z\). The following proof uses exact polynomial
calculations and a finite coefficient certificate.

The reversal of \(W_c\) in degree \(c+5\) is
\(W_c^*=A_0-z^{c+1}B_0\). Therefore
\(z^{c-1}W_c^*-W_c=B_0(1-z^{2c})\).
Since \(A_0,B_0\) are coprime and roots under consideration are nonzero,
reciprocal irreducible factors of \(W_c\) divide \(z^{2c}-1\), which is
square-free. Their roots also satisfy \(A_0^2-z^2B_0^2=0\). Now
\(A_0-zB_0=\Phi_7\), and \(A_0+zB_0\) has no cyclotomic factor.
The latter has degree six, so one only checks the orders
\(1,2,3,4,5,6,7,8,9,10,12,14,18\) with totient at most six.
At a primitive seventh root, \(W_c\) equals \((z^c-1)B_0\), giving the
stated condition. The common divisor calculation also excludes a
nonreciprocal factor occurring together with its reversal.

## Large gaps

Multiply by \((z-1)^2\), which only adds a reciprocal factor, and write
\[
F=(z-1)^2 W_c=z^{c-1}C+D,\quad
C=(z^3-1)(z^5-1),\qquad D=-(z^2-1)^2(z^2+1).
\]
Both \(C,D\) are reciprocal of degrees eight and six respectively.
Each has four coefficients of magnitude one. For \(c\ge19\) the two
blocks are disjoint, so \(F\) has squared coefficient norm eight and
degree \(N=c+7\).

Suppose another Laurent polynomial \(G\) has \(G\bar G=F\bar F\).
The extreme Laurent coefficients constrain its span to \(N\), with
endpoint coefficients of product \(-1\). Multiply by a signed monomial
to make \(G\) an ordinary polynomial of degree \(N\) and leading
coefficient one. Write \(G=z^N a(z^{-1})+b(z)\) by taking the lower
\(m=\lfloor N/2\rfloor\) coefficients for \(b\) and reversing the
remaining upper coefficients into \(a\). Then \(a(0)=1,b(0)=-1\).
The coefficients of \(z^NG\bar G\) in degrees below \(m\) all come
from \(ab\). The corresponding coefficients of \(z^NF\bar F\) all
come from \(CD\). In particular \(ab\equiv CD\pmod{z^{13}}\), since
\(m\ge13\).

The checker enumerates exactly the pairs of prefixes \(a,b\) of
length thirteen with this product congruence and combined squared
coefficient norm at most eight. It starts from the specified constants.
At each step the already chosen coefficients determine the cross terms
at the new degree, so the new coordinates satisfy one difference
equation. Each new coordinate has absolute value at most two, since
the constants consume weight two. Keeping every pair within the weight
budget gives the prefix counts
\[
1,3,10,20,24,32,56,42,36,30,24,18,8.
\]
All eight final prefixes already have product \(CD\) and weight eight.
Hence \(a,b\) have no further coefficients, and \(ab=CD\) exactly.

Comparing \(z^NG\bar G\) and \(z^NF\bar F\) again now gives
\(a\bar a+b\bar b=C\bar C+D\bar D\). The factors of \(CD\) are
\(\Phi_1^4\Phi_2^2\Phi_3\Phi_4\Phi_5\) up to a sign.
The checker enumerates all 120 assignments of these irreducibles to
\(a,b\) with constants \(+1,-1\). Exactly \((C,D)\) and \((-D,-C)\)
have the required combined norm. It follows that any such \(G\) is
\(F\) or its reversal up to a signed monomial.

For a factorization \(F=uv\), the polynomial \(u\bar v\) has the same
norm as \(F\). Its equality up to units with \(F\) or \(\bar F\) makes
\(v\) or \(u\) reciprocal, respectively. If \(F\) had at least two
nonreciprocal irreducible factors, one could split them between \(u,v\).
Neither of those products would be reciprocal because the common
divisor calculation excluded reversed pairs. Hence there is exactly
one nonreciprocal irreducible factor. There must be at least one,
because \(W_c\) has leading coefficient one, constant coefficient minus
one, and value seven at \(z=1\). Thus neither sign of its reversal is
equal to \(W_c\). This is an instance of the
[coefficient norm method of Sawin, Shusterman and Stoll](https://www.mathe2.uni-bayreuth.de/stoll/papers/SaShSt.pdf).

## Gaps one through eighteen

Remove any monomial factor \(z^k\) and divide by
\(\Phi_7\) for gaps seven and fourteen. For each resulting monic
polynomial, the checker computes the degrees of irreducible factors
of its square-free reductions modulo \(2,3,5\). Distinct-degree
factorization uses the Frobenius gcds with \(z^{p^k}-z\) in characteristic
\(p\). A proper integral factor would keep its degree in every such
reduction, so that degree would lie in the intersection of the proper
factor-degree sets obtained by summing subsets. All eighteen
intersections are empty. This completes the exact irreducibility
certificate without leaving a gap range to numerical testing.
