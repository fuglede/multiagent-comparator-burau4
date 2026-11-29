# The quadratic pairing at three consecutive heights

Write the normalized folding word in height form
\[
 W(t)=\prod_i B(t)^{h_i} A(t)^{m_i} B(t)^{-h_i} B(t)^e,
 \qquad e=1\text{ or }-1.
\]
The first-axis pairing is \(-(1+t)W(t)_{00}\) in the
original Artin coordinates. The checked first derivative
vanishes at each of the three heights considered below.
[First signed-height derivative](fold-first-pairing-jet.md)

## The quadratic coefficient

Use the formal substitution \(t=-\exp x\). Then
\(A(t)=\exp(xD)\) with \(D=\operatorname{diag}(-1,1,0)\).
Put \(B_0=B(-1)\) and \(D_h=B_0^h D B_0^{-h}\).
The linear part of an individual pivot is \(mD_h\),
and its quadratic part in \(m\) is \(m^2D_h^2/2\).
Variation of the stable conjugator gives terms linear
in \(m\) in the quadratic coefficient. The same is
true of the products with the derivative of the final
stable power. The constant term in the pivot exponents
is zero since \((B^e)_{00}=0\) identically for these
two values of \(e\).

Laurent inversion followed by conjugation by
\(\operatorname{diag}(1,1,-t)\) fixes \(B\) and
sends \(A\) to \(A^{-1}\). It fixes the first
entry of the product after replacing the pivot
exponents by their negatives. As a result, the
quadratic coefficient of \(W(-\exp x)_{00}\)
is unchanged by simultaneous sign reversal of all
\(m_i\). The terms linear in the \(m_i\) cancel.
We obtain
\[
 [x^2]W(-\exp x)_{00}=
 \tfrac12\sum_i m_i^2 H_e(h_i,h_i)
 +\sum_{i<j}m_i m_j H_e(h_i,h_j),
\]
where
\[
 H_e(h,k)=
 (B_0^h D B_0^{k-h} D B_0^{e-k})_{00}.
\]
Because \((B_0-I)^3=0\), this is an explicit
polynomial in the two signed heights. Writing
\(n=k-h\), a convenient form is
\[
 H_e(h,k)=
 (h^2-1,\ -h^2-2h)
 \begin{pmatrix}1-n^2&-n^2-2n\\2n-n^2&1-n^2\end{pmatrix}
 \begin{pmatrix}(e-k)^2-1\\2(e-k)-(e-k)^2\end{pmatrix}.
\]

## The three heights where the linear test vanishes

For \(e=1\) use the heights \(-1,0,1\).
On these heights the only nonzero entry of
\(H_1\) is \(H_1(1,-1)=72\). For \(e=-1\)
use \(-2,-1,0\), where the only nonzero entry
is \(H_{-1}(-2,0)=72\).

Suppose first that all the pivot exponents
have the same sign, allowing zero pivots
to be removed. For \(e=1\), the quadratic
coefficient is nonzero exactly when a pivot
at height one precedes a pivot at height
minus one. In the absence of that order,
split the pivot list into heights \(-1,0\)
followed by heights \(0,1\). With
\(H=\langle a,b^{-1}ab\rangle\), these two
parts lie in \(H\) and \(bHb^{-1}\),
respectively. Thus \(W\) is in \(HbH\)
and its first pairing is zero. If the order
occurs, the signed products have positive
sum and the pairing is nonzero.

For \(e=-1\), the same argument splits
the list into heights \(-1,0\) followed
by heights \(-2,-1\), unless a pivot at
minus two precedes a pivot at zero.
The split gives \(Hb^{-1}H\), and the
other case gives a nonzero quadratic
coefficient. This classifies the pairing
at arbitrary pivot count and magnitude
in the stated same-sign families.
[Checked HNN double-coset criterion](fold-third-pairing-path.md)

The mixed exponents \((1,1,-2,1)\) at the
ordered heights \((1,-1,1,-1)\), with
\(e=1\), have vanishing linear and quadratic
coefficients. The word has more than one
Britton-reduced stable step and its exact
original pairing has 22 Laurent terms.

## Four pivots at the two outside heights

At \(e=1\), allow arbitrary signed nonzero exponents
at the two outside heights. An alternating list of
at most four pivots with a forbidden order reduces,
after dropping initial heights minus one and terminal
heights one, to \((1,-1)\) or \((1,-1,1,-1)\).
The dropped factors act by scalar units on the pairing.
The two-pivot case has nonzero quadratic coefficient.

For the four-pivot case let the exponents be \(a,b,c,d\).
An exact zero requires
\[
 a(b+d)+cd=0.
\]
For the cubic coefficient, terms of even total degree
in the exponents vanish by Laurent inversion.
The linear part vanishes because each single-pivot
pairing at these heights is identically zero. For the
degree-three part, multiply the fixed conjugates \(D_h\)
in order and use the factorials in the exponentials.
The nonzero ordered triple products, after taking the
first entry against \(B_0\), are \((-1,1,-1)\) and
\((1,1,-1)\) with coefficient 72, and \((1,-1,-1)\)
and \((1,-1,1)\) with coefficient minus 72.
The cubic coefficient divided by 36 is
\[
 ab(a-b)+ad(a-d)+cd(c-d)+2(-abc-abd+acd+bcd).
\]
On the quadratic locus, substitute \(c=-a(b+d)/d\).
The expression becomes \(3ab(b+d)(a-d)/d\).
Since all four exponents are nonzero, \(b+d\ne0\).
The cubic condition forces \(a=d\) and \(c=-a-b\).

On this two-parameter locus the quartic coefficient
has total degree at most four and is even under
\((a,b)\mapsto(-a,-b)\). The pairing vanishes identically
on the lines \(a=0\), \(b=0\), and \(a+b=0\) by collecting
adjacent powers or applying the double-coset test.
The coefficient is thus \(ab(a+b)(u a+v b)\) for two
rational constants \(u,v\). Original Artin multiplication
at \((a,b)=(1,1),(1,2)\) gives quartic values 6,912 and
20,736. These determine the coefficient to be
\(3456 a^2b(a+b)\), which is nonzero on the required locus.
Conjugation by the plane reflection exchanges
\(b\) with \(b^{-1}\) and sends \(a_h\) to
\(a_{-h-1}^{-1}\), giving the same classification
at \(e=-1\).

## Six outside pivots with a vanishing total

For an alternating list of outside pivots with exponents
\(m_i\), the cubic calculation gives
\[
\frac{[x^3]W_{00}}{36}
=\sum_{i<j:\,h_i=1,\ h_j=-1}
 m_i m_j\left(m_i-m_j+2\sum_{k<i}m_k-2\sum_{k>j}m_k\right).
\]
The \(m_i-m_j\) terms come from repeated factors in the
ordered triple products. The earlier and later sums come
from the triples with distinct factors.

Consider six pivots in order \(1,-1,1,-1,1,-1\) with
nonzero exponents \(a,b,c,d,g,f\). Suppose the total
at height one is zero, so \(a+c+g=0\). The quadratic
coefficient divided by 72 is \(Q=ab+(a+c)d\).
On \(Q=0\), the contributions to the cubic coefficient
from pairs ending at \(f\) vanish. Their factor involving
\(f^2\) is proportional to \(a+c+g\). Their factor involving
\(f\) is \((a+c+g)^2-2Q\). The other pairs acquire the
additional factor \(-2(g+f)Q\), which also vanishes.
The cubic condition therefore reduces to the preceding
four-pivot condition. It gives \(d=a\), \(c=-a-b\),
and \(g=b\).

On this locus \(W_{00}\) vanishes identically on each of
\(a=0\), \(b=0\), and \(a+b=0\), by collecting powers at
the same height. Its quartic coefficient is even and has
degree at most four, so it is \(ab(a+b)\) times a homogeneous
linear form in \(a,b,f\). At \(f=0\) the last pivot is absent
and the preceding pivot multiplies the four-pivot pairing
by a unit with constant term one. The previous quartic
therefore determines the coefficients of \(a,b\) in
the linear form. The exact Artin value 13,824 at
\((a,b,f)=(1,1,1)\) determines the remaining coefficient.
The quartic is \(3456ab(a+b)(a+f)\). A zero forces \(f=-a\).

On that final locus the quintic coefficient is odd and
has degree at most five. Its quotient by \(ab(a+b)\)
lies in the span of \(1,a^2,ab,b^2\). Exact Artin evaluation
at \((1,1),(1,2),(2,1),(2,2)\) gives quotient values
\(-12096,-24192,-24192,-48384\), respectively. The evaluation
matrix is invertible, so the quintic is
\(-12096a^2b^2(a+b)\). It is nonzero at the required exponents.

For the other height total, remove the terminal \(B\)
and use entry \((0,1)\). In the active plane at height
\(-1\) or \(1\) the matrices have off-diagonal ratio
\(\ell/q\), with the same \(\ell,q\) at both heights.
Transposition therefore conjugates each factor by
\(\operatorname{diag}(1,1,\ell/q)\). Swapping the first
two coordinates exchanges the heights and negates the
exponents. It follows that reversing the list, swapping
its heights, and negating its exponents preserves
entry \((0,1)\). Thus a zero total at height minus one
also excludes a zero pairing. Plane reflection again
gives the \(e=-1\) case.

## An exclusion from a common exponent divisor

For \(e=1\), restrict to heights \(-1,0,1\).
Strip the initial factors in heights \(-1,0\) and
terminal factors in heights \(0,1\). They belong to
the corresponding axial stabilizers and multiply the
pairing by units. In a nontrivial case the remaining
list starts at height one and ends at height minus one.
Collect adjacent equal heights and drop zero exponents.
Let \(k\) count the remaining pivots at the two outside
heights, including the endpoints. If all remaining
exponents are divisible by a positive integer \(d>k-2\),
the pairing is nonzero.

To see this, put \(\lambda=-t\) and
\(P=(1+\lambda+\lambda^{-1})^2=p^2\). In the active-plane
matrices, conjugation by \(\operatorname{diag}(1,1,\ell/p)\)
makes the nonconstant projector on coordinates \(i,2\)
take the form
\[
\begin{pmatrix}P&P\\1-P&1-P\end{pmatrix}.
\]
The active factor is the identity plus \(\alpha-1\)
times this projector, with \(\alpha=\lambda^{m}\) at
height one and \(\alpha=\lambda^{-m}\) at height minus
one. The other axial coordinate has scalar
\(\alpha^{-1}\). The height-zero factors are diagonal
with entries \(\lambda^{-m},\lambda^m,1\).

With \(z=\lambda^d\), compute the \((0,1)\) entry
of the product over \(\mathbb C(z)[P]\), treating
\(P\) as an indeterminate. The degree-\(k\) coefficient
uses the linear term of every outside pivot. That
term is \((\alpha-1)(e_i-e_2)(e_i^\mathsf{T}+e_2^\mathsf{T})\).
Between distinct arms its contraction, including any
height-zero factor, is \(-1\). Between equal arms
there must be a nonzero height-zero pivot and the
contraction is its axial scalar minus one. The two
boundary coefficients are one, so the degree-\(k\)
coefficient is nonzero. At \(P=0\) and \(P=1\) one
of the two required transitions between distinct
axes through coordinate two is absent. Thus the
polynomial has a factor \(P(1-P)\), and the nonzero
quotient has degree \(k-2\).

The minimal polynomial of \(P(\lambda)\) over
\(\mathbb C(z)\) has degree \(d\).
The polynomial \(X^d-z\) is irreducible by Eisenstein,
and the \(d\) values \(P(\omega\lambda)\) for \(d\)-th
roots \(\omega\) are distinct because their Laurent
coefficients at \(\lambda\) are \(2\omega\).
The quotient of degree \(k-2<d\) cannot vanish at
\(P(\lambda)\), and neither can \(P(\lambda)(1-P(\lambda))\).
The reflection used above transports the conclusion
to heights \(-2,-1,0\) at \(e=-1\).

[Exact elimination for all six outside pivots](fold-six-outside-pivots.md)

The formulas and the exclusions are paper deductions.
The replay checks 360 arbitrary signed-height pairings
and 250 same-sign cases by multiplying the original
Artin matrices. It also checks the mixed-sign fixture,
the four-pivot cubic formula on 80 instances, the
determining quartic and quintic evaluations, and
75 instances of the common-divisor exclusion.

```sh
python3 -B notes/fold-second-pairing-jet.py
```
