# Small two-arc connector differences at seven odd gaps

Consider a cyclically reduced odd reflection word with seven odd gaps
around \(T\), two multiple-reflection arcs, and a three-plus-two
split of the five simple arcs. In the integral normalization write
\(r=a_1-a_3\) for the outer phase difference of the three-arc connector
and \(c=c_1-c_2\) for the difference of the two-arc connector.
All cases with \(1\le |c|\le7\) are excluded, for arbitrary \(r\),
all remaining phases, and both multiple-arc lengths and interior
powers. The separate equal-phase proof covers \(c=0\).

## Overlap and norm identities

Use \(s=-z-z^{-1}\), \(d=s-1\), \(\Delta=1-d^2\), and
\(N(f)=f\bar f\) for Laurent inversion. The connector diagonals
are \(p=d^2-d\Delta z^r\), \(q=\Delta z^c\). The normalized
Gram and axis equations give Laurent integral elements \(a,b,f\)
with
\[
 a\bar b=w=\bar q-p,\qquad
 N(f)=\frac{2-N(a)-N(b)-p q-\overline{p q}}s .
\]
The unit-axis criterion excludes every split where one of \(a,b\)
is a Laurent unit. The three-arc palindrome already covers \(r=0\).
Inverting \(z\) simultaneously changes the signs of \(c,r\),
so we take \(r>0\) and both signs of \(c\).
[Gram and palindrome arguments](fold-seven-gap-palindromic-three-connector.md)
[Unit-axis criterion](fold-seven-gap-three-two-unit-axis.md)

## Common roots in the large range

Write \(D=d\Delta\) and \(B_c=\Delta z^{-c}-d^2\), so
\(w=B_c+D z^r\). The polynomials \(B_c,D\) have no common
nonzero root, since \(d=0\) gives \(B_c=z^{-c}\) and
\(\Delta=0\) gives \(B_c=-1\). A common root \(z\) of
\(w,\bar w\) satisfies \(N(B_c)=D^2\). Put \(k=|c|\).
The resulting equation in \(d\) is
\[
 H_k(d)=\Delta^3+d^4-d^2\Delta\,C_k(-1-d)=0,
 \qquad C_k(z+z^{-1})=z^k+z^{-k}.
\]
The polynomials \(C_k\) follow from \(C_0=2,C_1=X\) and
\(C_{k+1}=X C_k-C_{k-1}\).

For \(k=1\) the polynomial
\(H_1=-d^6-d^5+3d^4+d^3-2d^2+1\) is irreducible by
reduction modulo three. It has a real root \(\beta\)
in \((32/25,129/100)\). An embedding taking the value of
\(d\) at a common root to \(\beta\) sends \(z\) to
\(-t\) or \(-t^{-1}\), where \(5/3<t<7/4\) and
\(t+t^{-1}=1+\beta\). Both values would be common roots
because \(w,\bar w\) exchange under inversion. At \(-t\)
the absolute value of \(-B_1/D\) is
\[
 \frac{\beta}{\beta^2-1}-\frac1{\beta t}.
\]
The rational bounds place it strictly between \(1\) and \(t\).
Because \(H_1(\beta)=0\), the ratio for \(c=-1\) is its
multiplicative reciprocal in absolute value. Neither equals
\(t^r\) for any integer \(r\).

For \(k=2\) the polynomial is
\(H_2=2d^5+2d^4-2d^3-2d^2+1\). Every root in a field
with an extension of the two-adic valuation has
\(\nu_2(d)=-1/5\). For a nonnegative valuation only the
constant term could have minimal valuation. For a negative
valuation, the degree-five term has valuation strictly below
all other nonconstant terms, so its valuation must equal
that of the constant term. From \(d=-1-z-z^{-1}\) we get
\(\nu_2(z)=\pm 1/5\). Invert the common root if needed
to make \(\nu_2(z)=-1/5\). Then \(\nu_2(D)=-3/5\).
The two summands of \(B_c\) have distinct valuations, which
give \(\nu_2(B_2)=-2/5\) and \(\nu_2(B_{-2})=-4/5\).
Thus \(z^r=-B_c/D\) forces \(r=-1\) or \(r=1\),
respectively. This excludes common roots in the large range.

For \(3\le k\le6\), each \(H_k\) is monic up to sign and
the modular factor-degree replay proves irreducibility.
It has a real root \(\beta<-3\), since \(H_k(-3)=-287\)
and its leading term is positive as \(d\) tends to negative
infinity. Embed a putative common root into this conjugate
and invert if needed so \(z=t>1\). For both signs of \(c\),
\[
 |-B_c/D|=\frac{t^{-c}}{|\beta|}
                 +\frac{|\beta|}{\beta^2-1}<t^k,
\]
using \(t^{-c}\le t^k\), \(1/|\beta|<1/3\) and
\(|\beta|/(\beta^2-1)<3/8\). Thus no \(r\ge k\) gives a
common root.

For \(k=7\), the common-root polynomial, up to sign, is
\[
 (d^3+2d^2-d-1)
 (d^8+5d^7+4d^6-9d^5-8d^4+5d^3+d^2-d+1).
\]
The degree-eight factor is irreducible by reduction
modulo three and contains the real root below \(-3\)
given by the same endpoint argument. The cubic's roots
are the three values of \(d=-1-z-z^{-1}\) for primitive
seventh roots \(z\), all in \([-3,1]\). Thus the real
embedding argument also excludes every common root from
the degree-eight factor when \(r\ge7\). The only remaining
possibility is \(\Phi_7\). At a primitive seventh root
\(c=\pm7\) and the equation \(w=0\) gives \(7\mid r\),
because \(w=F+d\Delta(z^r-1)\) there with
\(F=z^{-3}\Phi_7(z)\) and \(d\Delta\ne0\).

## Excluding a coordinate associated to the seventh factor

Suppose \(c=\pm7\) and \(7\mid r\), with \(r>0\).
At a primitive seventh root \(\zeta\),
\[
 \zeta w'(\zeta)=\zeta F'(\zeta)+\Delta(dr-c).
\]
The first term is nonzero and purely imaginary, since
\(F\) is reciprocal, and the second is real. Hence
\(\Phi_7\) is a simple factor. If an axis coordinate is
associated to \(\Phi_7\), the other has the norm of \(w/F\).
Since \(p=q=\Delta\) at \(\zeta\) and
\(|\zeta F'(\zeta)|=7/|\zeta-1|\), the Gram numerator there
is
\[
 1-\Delta^2\left(2+\frac{(dr-c)^2|\zeta-1|^2}{49}\right).
\]
For \(c=7\) use \(\zeta=\exp(4\pi i/7)\).
Here \(s>0\), \(-d>3/7\), \(\Delta>33/49\),
and \(|\zeta-1|^2>2\) by the seventh-root bounds in the
[equal-phase proof](fold-seven-gap-three-two-c-zero.md). With \(r\ge7\), \(|dr-c|>3\), and
the numerator is negative.

For \(c=-7\) use \(\zeta=\exp(6\pi i/7)\).
Then \(9/5<s<181/100\), as follows from
\(s^3-s^2-2s+1=0\), the signs at the endpoints and
its monotonicity for \(s>\sqrt3\).
Thus \(d>4/5\), \(\Delta>1/3\), \(|\zeta-1|^2>19/5\),
and \(|dr-c|>63/5\). The numerator is negative since
\(\frac19(2+\frac{81}{25}\frac{19}5)>1\).
In both cases \(s>0\), so the Gram norm cannot have the
required value.

## Two-block prefix certificate

Set \(L=\max(2,2+c)\). The polynomial \(z^3D\) has
ascending coefficients \((1,3,5,6,5,3,1)\). Multiply it
by \((z-1)^2\) to obtain the reciprocal polynomial \(U\)
of degree eight. Put \(V=z^L(z-1)^2 B_c\). For large \(r\)
the ordinary representative of \((z-1)^2w\) is
\[
 C=z^n\bar U+V,\qquad n=r+L+5 .
\]
The blocks are disjoint. The leading and constant
coefficients are \(1,-1\), and the coefficient square sum
is the combined square sum \(W\) of \(U,V\).

Suppose \(N(Y)=N(C)\), and normalize \(Y\) by a signed
monomial to degree \(n\), leading coefficient \(1\), and
constant coefficient \(-1\). For a prefix length \(m\)
with \(n\ge2m-1\), take the reversed high prefix \(A\)
and low prefix \(B\) of \(Y\). The extreme norm coefficients
give \(AB\equiv UV\pmod{z^m}\). The replay enumerates
the pairs coefficient by coefficient with \(A(0)=1\),
\(B(0)=-1\) and combined square sum at most \(W\).

For an exact trimmed pair \(A_0B_0=UV\), define
\[
 h=N(U)+N(V)-N(A_0)-N(B_0).
\]
A common zero buffer of length at least \(K-1\) beyond
these trimmed prefixes separates their exterior blocks
from the remaining terms of \(Y\) by at least \(K\).
The replay checks that the original blocks of \(C\) are also
separated by at least \(K\) for every certificate used.
Consequently the coefficients of \(h\) at lags less than \(K\)
must be autocorrelations of the remaining terms of \(Y\).
Their \(K\)-by-\(K\) Toeplitz matrix must be positive
semidefinite. Its quadratic form against a real coefficient
vector is the constant coefficient of a product of two norms
and equals a sum of squares.

The replay discards a pair when exact rational symmetric
elimination certifies a violation. A positive pivot permits
a Schur complement. A negative pivot, or a zero pivot with
a nonzero entry in the residual row, detects a violation.
At the displayed prefix lengths, only \((U,V)\) and the
signed swap \((-V,-U)\) survive, both consuming the full
square sum \(W\).

| \(c\) | Prefix length \(m\) | Large range begins at \(r\) |
| ---: | ---: | ---: |
| \(-7\) | 19 | 30 |
| \(-6\) | 21 | 34 |
| \(-5\) | 24 | 40 |
| \(-4\) | 23 | 38 |
| \(-3\) | 32 | 56 |
| \(-2\) | 12 | 16 |
| \(-1\) | 12 | 16 |
| \(1\) | 14 | 19 |
| \(2\) | 18 | 26 |
| \(3\) | 27 | 43 |
| \(4\) | 26 | 40 |
| \(5\) | 28 | 43 |
| \(6\) | 24 | 34 |
| \(7\) | 21 | 27 |

Thus \(Y\) is \(C\) or its reversal up to a signed monomial.
If \(w\) had two nonreciprocal factors, partition \(C\)
into two nonreciprocal factors. Opposite pairs are absent.
Reversing one part preserves the norm but produces neither
of the two possibilities. The common-root classification
allows only a simple \(\Phi_7\) as a reciprocal factor.
Thus an axis split puts a Laurent unit or this seventh factor
on one of the coordinates, both excluded.

## Finite remainders

The replay checks 448 positive \(r\) values below the
cutoffs, intersecting the possible factor degrees across
square-free modular reductions with preserved degree.
It uses primes up to 19. In seven of these cases the only
split is \(\Phi_7\) and an irreducible quotient, covered
by the seventh-factor argument. There are six other splits,
whose two factors are individually certified irreducible.
The coordinate norms must be those of the two factors in
either order. Each row gives
a rational trace \(X=z+z^{-1}\) on the unit circle
and the required Gram norm \(N(f)\).

| \((r,c)\) | Factor degrees | \(X\) | Required \(N(f)\) |
| --- | --- | --- | --- |
| \((1,-7)\) | 5 and 5 | \(-3/2\) | \(-283/512\) |
| \((4,-7)\) | 4 and 7 | \(1\) | \(-24\) |
| \((5,-5)\) | 5 and 5 | \(-3/2\) | \(-89/256\) |
| \((3,-3)\) | 4 and 4 | \(-3/2\) | \(-17/64\) |
| \((2,2)\) | 4 and 5 | \(3/2\) | \(-18025/256\) |
| \((9,3)\) | 8 and 9 | \(-3/2\) | \(-194333/65536\) |

The exact evaluations use
\(p q+\overline{p q}=d^2\Delta C_{|c|}(X)-d\Delta^2 C_{|r+c|}(X)\).
These negative values contradict Laurent-norm nonnegativity
on the unit circle, excluding all six splits.

Run from the repository root.

    python3 -B notes/fold-seven-gap-three-two-small-c/check.py

The factor and norm reductions are paper deductions with exact
external arithmetic. The \(|c|=7\) cutoffs were also found
independently by the fixed short-phase computation.
