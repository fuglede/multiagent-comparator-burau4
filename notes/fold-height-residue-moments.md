# Pivot-height residues in a folding kernel word

Write the height-zero word as
\[
 W=\prod_i B^{h_i}A^{m_i}B^{-h_i}
\]
in the normalized representation. Let \(P(z)=\sum_i m_i z^{h_i}\).
The [checked raw height moments](fold-raw-height-moments.md)
force \((z-1)^4\) to divide \(P\) for a kernel word.
Specializations at one and at a primitive sixth root
give the additional factors \(z+1\) and \(z^2+z+1\).

## The diagonal derivative

At a nonzero parameter \(t_0\) write
\(J(F)=t_0F'(t_0)F(t_0)^{-1}\). The product rule is
\[
 J(FG)=J(F)+F(t_0)J(G)F(t_0)^{-1}.
\]
The matrix \(A(t)\) is diagonal with weights
\((-1,1,0)\) in \(-t\), so \(J(A^m)\) has diagonal
\(m(-1,1,0)\). At both selected parameters \(B(t_0)\)
is monomial. In a conjugated pivot \(X A^mX^{-1}\),
where \(X=B^h\), the terms from \(J(X)\) and
\(-J(X)\) cancel on the diagonal, since the conjugated
pivot specializes to a diagonal matrix. Thus its
diagonal derivative is \(m(-1,1,0)\) permuted by the
\(h\)-th power of the permutation of \(B(t_0)\).
The specialized pivots are diagonal, so the product's
diagonal derivatives add.

At \(t=1\) the permutation exchanges coordinates zero and
one. Vanishing of the derivative gives
\(\sum_i m_i(-1)^{h_i}=0\).
At a primitive sixth root \(\zeta\), the normalized
parameters satisfy \(s=1\) and \(p=s-1=0\).
The permutation of \(B(\zeta)\) is \((0\ 1\ 2)\).
In this case vanishing of the three diagonal derivatives
equates the total \(m_i\) in each of the three residue
classes of \(h_i\) modulo three. Their sum is zero by the
raw zeroth moment, hence each total is zero.

## Two consequences

Shift \(P\) by a Laurent monomial to work with an ordinary
polynomial. The raw powers through degree three imply
vanishing of the first four derivatives of orders zero
through three at one by changing to falling factorials.
The diagonal derivatives give \(P(-1)=0\) and vanishing
at a primitive third root. The factors are coprime over
the rationals and monic over the integers. Consequently
\[
 (z-1)^4(z+1)(z^2+z+1)\mid P(z).
\]
If the pivot heights span at most six, the total exponent
at every height is zero. At span seven, any nonzero
\(P\) is an integer monomial multiple of the displayed
product.

There is also an exclusion on an unbounded interval with
exactly five distinct heights of both parities. For distinct
heights \(x_i\), the first four moment rows have rank four.
Their null line has coordinates
\(1/\prod_{j\ne i}(x_i-x_j)\), by interpolation of
polynomials of degree at most three. The two parity totals
must vanish separately. If one parity occurs once, its
single coordinate is nonzero on this null line. Otherwise
the minority parity occurs twice, at \(a,b\). Write \(Q\)
for the monic cubic with roots the other three heights.
The sum of those two null coordinates is zero exactly
when \(Q(a)=Q(b)\). But
\[
 \frac{Q(b)-Q(a)}{b-a}
 =a^2+ab+b^2-(a+b)\sum x_j+\sum_{i<j}x_i x_j,
\]
where the last two sums range over the three majority
heights. The right side is odd, since \(a,b\) have one
parity and all three other heights have the opposite
parity. Thus five distinct heights with both parities
also force every total exponent to vanish.

The width-seven product has nonzero coefficients at heights
\(0,1,3,4,6,7\), with respective weights
\(1,-2,1,1,-2,1\). The word formed by those labelled
pivots meets all the moment and residue equations and
has nonidentity Laurent matrix on original Artin replay.
This is a limit of the stated conditions.

## The extra multiplicity for a half-turn square

For the half-turn word of signed stable exponent \(e\),
write \(Q(z)=\sum_i m_i z^{h_i}\). The square's height
polynomial is \(P(z)=Q(z)-z^eQ(z^{-1})\), by the
checked description of its pivot labels. In particular
\(P(z)=-z^eP(z^{-1})\). For \(r=1,-1\), use the formal
function \(F_r(x)=\exp(-ex/2)P(r\exp x)\).
It satisfies \(F_r(x)=-r^e F_r(-x)\) and has the same
order at zero as \(P\) at \(r\).

At one the order is odd and therefore at least five.
At minus one, an odd \(e\) makes the order even, and
the residue condition makes it at least two. The
half-turn square's polynomial, if nonzero, consequently
has span at least eight for even \(e\) and nine for
odd \(e\).

When the stable letters all have one sign, the pivot
heights are strictly monotone after collecting equal
heights, and lie between zero and \(e\). If \(|e|\le7\)
and the trace is one, the span bound gives \(P=0\).
Thus the pivot exponents at \(h\) and \(e-h\) agree.
The gaps between the pivots, including the endpoints,
are determined by their heights. The written folding
word is a palindrome, so its half-turn square is trivial.

The products \((z-1)^5(z+1)^{1+(e\bmod2)}(z^2+z+1)\)
for \(e=8,9\) are antisymmetric and attain the two
span bounds. Taking their coefficients below \(e/2\)
as \(Q\) gives explicit height-labelled examples.
The exact replay detects both Laurent squares.

Lean checks the parity condition via the action of the free
group on the integer line. The \(a\) generator translates by
one and the \(b\) generator negates. The even folding subgroup acts
by translations, so its commutator subgroup acts trivially.
The checked parity-cover criterion puts a kernel word in
this subgroup. The translation of a pivot of height (h)
is its exponent times \((-1)^h\). This gives the signed
parity moment and the two separate totals in
`parity_moment_of_kernel` and `parity_totals_of_kernel`.
[Lean parity proof](../Proofs/HeightParityMoments.lean)

The sixth-root calculation and the span consequences are
paper proofs.
The replay checks both exact diagonal derivative formulas
on 120 signed-height words, the five-height parity
calculation on a finite interval, and the original
Artin matrix of the width-seven fixture.

```sh
lake build Proofs.HeightParityMoments
(ulimit -s unlimited && lake env leanchecker Proofs.HeightParityMoments)
python3 -B notes/fold-height-residue-moments.py
```
