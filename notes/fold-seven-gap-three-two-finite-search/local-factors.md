# Local norm restrictions on two nonunit axis coordinates

For a three/two connector split with arbitrary end differences \(r,c\),
put \(p=d^2-d\Delta z^r\), \(q=\Delta z^c\), \(w=\bar q-p\).
Any identity square with first axis coordinates \(a,b\) gives
\(a\bar b=w\) and a Laurent polynomial \(f=\eta/s\) with
\[
 N(f)=d^2 N(q_0)N(d+z^r)
        +\frac{(N(a)-1)(N(b)-1)}{s}.
\]
This follows from \(N(a)N(b)=N(w)\) and
\(1-N(p)-N(q)=d^2\Delta N(d+z^r)\).

## At the third roots

Write \(\xi=e^{2\pi i/3}\). The norms \(N(a),N(b)\) lie in
\(\mathbb Z[d]\), since reciprocal Laurent polynomials are integral
polynomials in \(z+z^{-1}=-1-d\). At \(\xi\), \(d=0\), \(s=1\),
\(p=0\), and \(w=\xi^{-c}\). The algebraic integers \(a(\xi),b(\xi)\)
are units because their product is a unit. Their norms are both
one. Write \(N(a)=1+A d+O(d^2)\), \(N(b)=1+B d+O(d^2)\) for
integers \(A,B\). Since
\(w=z^{-c}+d z^r+O(d^2)\), the product norm gives
\[
 A+B=\xi^{c+r}+\xi^{-c-r}\in\{2,-1\}.
\]
The norm identity shows \(N(f)\) divisible by \(d^2\). The
Laurent polynomial \(d\) is associate to the irreducible reciprocal
\(\Phi_3(z)\), so \(d\) divides \(f\) in the Laurent ring. Evaluating
its divided norm gives
\[
 N(f/d)(\xi)=1+AB.
\]
Since this is a nonnegative integer, if \(A+B=-1\) then
\(\{A,B\}=\{0,-1\}\). If \(A+B=2\), the candidates are
\(\{0,2\}\) or \(\{1,1\}\). The latter would make the norm
two, impossible in the Eisenstein integers: the norm of \(x+y\xi\)
is \(x^2-xy+y^2\), which is \(0\) or \(1\) modulo three.
Thus one of the two coordinate norms must be congruent to one
modulo \(d^2\), and its partner has the forced derivative.

## At minus one for odd r

Put \(z=-e^{iu}\). Here \(d=1-u^2+O(u^4)\),
\(\Delta=2u^2+O(u^4)\), \(N(q_0)=u^2+O(u^4)\),
and \(w(-1)=-1\). The norms have forms \(N(a)=1+A u^2+O(u^4)\)
and \(N(b)=1+B u^2+O(u^4)\) with \(A,B\in\mathbb Z\),
since \(z+z^{-1}=-2+u^2+O(u^4)\).
For odd \(r\), \(w=-1+2(-1)^c u^2+O(u^3)\), so
\(A+B=-4(-1)^c\).
The norm of \(f\) vanishes to order at least four, with fourth
coefficient \(r^2+AB/2\). Hence \(f\) is divisible by \((z+1)^2\)
and \(r^2+AB/2\) is the square of an integer. In particular
\(A,B\) are even. With \(A=2k\), this is the integral restriction
\[
 L^2+2(k+(-1)^c)^2=r^2+2.
\]

## At fourth roots when four divides r

At \(z=i\), \(s=0\), \(d=-1\), \(w=-1\), so
\(N(a)=N(b)=1\). Expand in \(s\) instead of \(d\), with
\(N(a)=1+A_4s+O(s^2)\), \(N(b)=1+B_4s+O(s^2)\).
If \(4\mid r\), the first term of \(N(f)\) above vanishes to order
at least two in \(s\), and \(A_4B_4\) is its linear coefficient.
Since \(N(f)(i)=0\) implies \(f(i)=0\), this coefficient must
vanish by reciprocal irreducibility of \(\Phi_4\). Thus
one of \(A_4,B_4\) is zero. The other is
\(-2(i^c+i^{-c})\), from the expansion
\(w=-1+2s\,i^{-c}+O(s^2)\) along the unit circle.
