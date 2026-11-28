# Unit phase sums in the seven-gap three/two connector split

Use the [all-phase axis setup](fold-seven-gap-three-two-unit-axis.md).
Five single-reflection arcs form connectors of lengths three and two
between two multiple-reflection arcs. Write \(r=a_1-a_3\) and
\(c=c_1-c_2\) for the differences of their outer phases. If
\(r+c=1\) or \(r+c=-1\), the cyclic word has no identity square.
The other phases and both interior words are unrestricted.

The two transported first axis coordinates satisfy
\[
 a\bar b=w=\Delta z^{-c}-d^2+d\Delta z^r.
\]
If \(r+c=1\), then \(d+z^{-1}=-(1+z)\), so
\[
 w=z^{-2}W_r,\qquad W_r=z^r C-D,\qquad
 C=\Phi_2^3\Phi_4,\quad D=\Phi_3^2.
\]
Here \(C,D\) are coprime reciprocal polynomials of degrees five
and four. Laurent inversion of the original formula exchanges
\(r+c=1\) with \(r+c=-1\). Within \(r+c=1\), inversion gives
\(z^5 W_r(z^{-1})=z W_{-r-1}(z)\). Hence it suffices to prove
irreducibility of the overlap up to units for \(r\ge0\).

## Reciprocal factors

If \(W_r(z)=\bar W_r(z)=0\) at a nonzero \(z\), then \(C(z),D(z)\)
are nonzero and \(z^r=D(z)/C(z)\). The reciprocal equation gives
\[
 (D(z)/C(z))^2=z^{-1},\qquad z^{2r+1}=1.
\]
At a common root we therefore have \(d^4=(1-d)\Delta^2\), by
multiplying the equations
\(d^2=-\Delta(1+z)z^r\) and its reciprocal. The difference factors as
\[
 d^4-(1-d)\Delta^2=(d^2+d-1)(d^3-d^2+1).
\]
The cubic is irreducible, since neither possible rational root
\(\pm1\) works. Its discriminant is \(-23\), so it has nonreal
conjugates. But \(d=-1-z-z^{-1}\) is totally real at a root of
unity, ruling out the cubic. The quadratic factor is
\(z^{-2}\Phi_5(z)\). At primitive fifth roots the equation
\(z^{2r+1}=1\) requires \(r\equiv2\pmod5\).
The polynomial \(z^2 C-D\) has nonzero remainder
\(-2z-4z^2-2z^3\) modulo \(\Phi_5(z)\). Thus \(W_r\) has no
reciprocal irreducible factor.

## The large-gap norm split

For \(r\ge11\), put \(F=(z-1)W_r=z^N\bar U+V\), where \(N=r+6\),
\(U\) is the reversal of \((z-1)C\), and \(V=-(z-1)D\).
Both blocks have constant coefficient one. They are disjoint
in \(F\), so the sum of squares of its integer coefficients is
the sum of their weights, which is 18.

Let \(Y\) be an integer polynomial with nonzero constant and
\(Y\bar Y=F\bar F\). That product's highest Laurent coefficient
gives \(\deg Y=N\) and endpoint coefficients both one after an
overall sign. Split \(Y=z^N\bar A+B\) at its midpoint, assigning
a potential middle coefficient to either block. In
\(z^NY\bar Y\), its coefficients through degree eight depend
only on the product \(AB\), because \(N\ge17\). Thus
\(AB\equiv UV\bmod z^9\), and the first nine coefficients of
\(A,B\) have combined square sum at most 18.

The replay enumerates these paired prefixes. For a fixed next
coefficient of \(A\), the congruence determines the next
coefficient of \(B\) because the constants are one. Four pairs
remain, all exact products \(UV\) and all using the full weight
18, so there are no additional coefficients. For a full pair,
the same-norm condition also requires
\(A\bar A+B\bar B=U\bar U+V\bar V\). Only the original pair
and its swap satisfy this. The only possibilities for \(Y\)
are therefore \(F\) and its reversal, up to sign.

If \(W_r\) had two nonconstant factors, both would be
nonreciprocal by the preceding root argument. Factoring \(F\)
with \(z-1\) attached to one factor and reversing the other one
would preserve its norm. The resulting polynomial would have
to equal \(F\) or its reversal up to sign. Cancellation would
then make one of those factors reciprocal, a contradiction.

## The small gaps and the axis consequence

For \(r=0,\ldots,10\), remove the initial monomial factor and
intersect possible factor degrees from square-free reductions
modulo \(2,3,5\). The exact replay gives an empty set of proper
factor degrees for each of the eleven polynomials. Thus \(w\)
is irreducible up to units for every pair with \(r+c=\pm1\).
At least one of \(a,b\) is a Laurent unit, and the all-phase
unit-axis theorem then contradicts reducedness.

Run the exact checks from the repository root.

    python3 -B notes/fold-seven-gap-three-two-unit-phase-sum/check.py

The factor and axis arguments are paper proofs with exact arithmetic
replays outside Lean.
