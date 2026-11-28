# Batched exact tests of three/two reciprocal factors

In the seven-gap three/two split, put \(d=-1-z-z^{-1}\),
\(\Delta=1-d^2\), \(r=a_1-a_3\), and \(c=c_1-c_2\).
For \(w=\Delta z^{-c}+d\Delta z^r-d^2\), the ordinary
representatives of \(w\) and its Laurent reversal have
gcd \(1\), except when both phases are multiples of seven,
in which case the gcd is \(\Phi_7\). The exact certificate
below verifies this throughout \(\max(|r|,|c|)\le335\).
The same method also passes at radius 4096.
[Connector overlap](fold-seven-gap-three-two-unit-axis.md)

## Trace reduction

A common nonzero root has \(d\Delta\ne0\).
Set \(x=z^r\), \(y=z^{-c}\), and \(A=d^2/\Delta\).
The overlap and its reversal give \(y+dx=A\) and
\(y^{-1}+d x^{-1}=A\). Multiplying
\((A-dx)(A-dx^{-1})=1\) and
\((A-y)(A-y^{-1})=d^2\) gives
\[
 x+x^{-1}=\frac{d^4-\Delta^3}{d^3\Delta},\qquad
 y+y^{-1}=\frac{d^4+\Delta^3}{d^2\Delta}.
\]
Define \(T_0=2\), \(T_1=-1-d\), and
\(T_{n+1}=(-1-d)T_n-T_{n-1}\), so
\(T_n(d)=z^n+z^{-n}\). A common root therefore gives a
common zero of the integer polynomials
\[
 P_{|r|}=d^3\Delta T_{|r|}-d^4+\Delta^3,\qquad
 Q_{|c|}=d^2\Delta T_{|c|}-d^4-\Delta^3.
\]
For \(|r|\ge2\), the top term in \(P_{|r|}\) comes
from \(d^3\Delta T_{|r|}\) and has coefficient \(\pm1\).
The minimal polynomial of the common value of \(d\) is
then monic and integral.

## The seventh factor

Let \(K=d^3+2d^2-d-1\), the minimal polynomial of
\(-1-z-z^{-1}\) at a primitive seventh root of unity.
Indeed \(z^3K(-1-z-z^{-1})=-\Phi_7(z)\).
Modulo \(K\) we have \(A=1+d\), and the trace equations
have \(x=y=1\) and both traces equal to two. Since
\(T_n=2\) at these roots for \(7\mid n\), divide
\(P_n,Q_n\) by one copy of \(K\) when \(7\mid n\).
Division removes no factor whose root corresponds to a
\(z\) other than a primitive seventh root.

At a primitive seventh root, \(d\) and \(A=1+d\) are
real and \(|x|=|y|=1\). Taking the squared modulus of
\(y=(1+d)-dx\) gives
\(2d(1+d)(1-\operatorname{Re}x)=0\).
As \(d(1+d)\ne0\), we have \(x=y=1\).
Thus \(\Phi_7\) divides \(w\) exactly when \(7\mid r,c\).
At such a root, logarithmic differentiation gives
\[
 z w'(z)=-K'(d)\,z d'(z) +\Delta(dr-c).
\]
The first term is purely imaginary and nonzero because
\(z d'(z)=z^{-1}-z\) and \(K\) has simple roots.
The second term is real, so the factor is simple.

## Exact modular sieve

A monic common integer factor of the stripped \(P_{|r|}\)
and \(Q_{|c|}\) retains its positive degree after reduction
at every prime. A prime discards a phase pair only if its
reduced polynomials have constant gcd. The checker computes
these tests in batches.

1. Form the product of the live \(Q\) polynomials modulo
   the prime. A balanced product and remainder tree gives
   its remainder modulo every live \(P\) polynomial.
2. Factor the gcd of each \(P\) and its remainder. Every
   common irreducible factor of any \(P,Q\) occurs in one
   of these factorizations.
3. Form the product of the resulting distinct irreducibles.
   For each \(Q\), factor the gcd with that product and
   index its irreducibles by a bitset of the live columns.
   Intersect each row with the union of its matching columns.
4. Test both signs of \(c\) for every remaining pair of
   absolute phases by exact integer gcds of \(w\) and its
   reversal. Simultaneously negating \(r,c\) exchanges
   \(w\) with its reversal. Use the same direct gcds for
   \(r=0,1\), where the monicity argument need not apply.

In radius 335, the modular sieve starts with 112,224 pairs
of absolute phases with \(r\ge2\). The candidate counts
after the primes \(2,3,5,7,11\) are
\(28026,481,20,8,0\). The 672 low-phase pairs pass the
integer gcd comparison. Radius 4096 has no candidates left
after prime 17. These are exact external computations.

Run the following from the repository root with python-flint
0.8.0 available. The last invocation also exercises the
direct integer gcd path on surviving modular candidates.

    python3 -B notes/fold-seven-gap-three-two-batched-reciprocal/check.py 335
    python3 -B notes/fold-seven-gap-three-two-batched-reciprocal/check.py 4096
    python3 -B notes/fold-seven-gap-three-two-batched-reciprocal/check.py 64 --primes 2
