# Seven-gap three/two connectors with small nonzero phase sum

Consider the [normalized seven-gap three/two split](fold-seven-gap-three-two-unit-axis.md)
with three simple phases \(a_1,a_2,a_3\) in one connector and two
\(c_1,c_2\) in the other. Set \(r=a_1-a_3\), \(c=c_1-c_2\), and
\(k=r+c\). There is no identity-square candidate with
\(2\le |k|\le 7\). This holds with both other simple phases and
both arbitrary arc interiors unrestricted.

Write \(d=-1-z-z^{-1}\), \(\Delta=1-d^2\), and
\(w=\Delta z^{-c}+d\Delta z^r-d^2\). An identity square requires
\(a\bar b=w\) for two integral Laurent axis coordinates, with
\(\bar z=z^{-1}\). The [unit-coordinate proof](fold-seven-gap-three-two-unit-axis.md)
excludes a Laurent unit in either coordinate. The [seventh-factor proof](fold-seven-gap-three-two-affine-exceptions/seventh-factor.md)
excludes a coordinate associate to \(\Phi_7\). The
[phase inversion symmetry](fold-seven-gap-three-two-finite-search.md)
permits taking \(k>0\).

## Reduce each fixed sum to a finite interval

Set \(B=\Phi_2^2\Phi_4\), \(D=\Phi_3^2\), \(T=(z-1)^2\), and
\(C=B(z^{k-1}\Phi_3-1)\). Since \(d=-z^{-1}\Phi_3\) and
\(\Delta=-z^{-2}B\), the overlap satisfies
\[
 z^2 w=z^{r-k}C-D.
\]
For an ordinary polynomial \(A\), write
\(A^\vee=z^{\deg A}\bar A\). In either tail use the following
polynomial representative \(F=z^N\bar U+V\) of \(Tw\) up to a
signed monomial and possible inversion.

| Direction | Range | \(N\) | \(U\) | \(V\) |
| --- | --- | ---: | --- | --- |
| Positive | \(r\ge k\) | \(r+7\) | \((TC)^\vee\) | \(-TD\) |
| Negative | \(r\le -1\) | \(-r+k+6\) | \((-TC^\vee)^\vee\) | \(TD\) |

The negative representative is \(TD-z^{-r-1}TC^\vee\), obtained
by reversing the variable and shifting the degree-six block to
start at zero. Both representatives have leading coefficient one
and constant \(V(0)\in\{1,-1\}\) whenever the blocks are disjoint.

Let \(N(Y)=Y\bar Y\) denote the Laurent norm. Suppose
\(N(Y)=N(F)\) with \(Y\) integral Laurent. The extreme term of
the norm determines the span of \(Y\) and the product of its
extreme coefficients. A signed monomial normalizes \(Y\) to have
ordinary degree \(N\), leading coefficient one, and constant
\(V(0)\). The constant coefficient of the norm fixes the sum of
squares of the coefficients of \(Y\). For disjoint blocks of \(F\)
this sum is the combined coefficient square sum of \(U,V\).

For a half length \(m\le\lfloor(N+1)/2\rfloor\) at least as large
as \(\deg U+1,\deg V+1\), let \(A,B_0\) be the first \(m\)
coefficients from the high and low ends of \(Y\), respectively,
listed from each endpoint. The norm coefficients at lags
\(N,N-1,\ldots,N-m+1\) require
\[
 AB_0\equiv UV\pmod{z^m}.
\]
The proof enumerates the two prefixes one coefficient at a time.
At each index the product equation determines the second new
coefficient from the first, and the unused square sum bounds the
first. An exact Toeplitz test below discards some prefixes. This
test requires the trimmed prefixes to multiply to the full
\(UV\), so the finite list of applicable pairs can be found by
integer polynomial factorization of \(UV\).

### Toeplitz test for an exact outer product

Let \(A_0,B_0\) be trimmed prefixes at some step, and suppose they
multiply to \(UV\). If the two prefixes have at least \(K-1\)
trailing zero coefficients in common, every still unknown
coefficient of \(Y\) is at distance at least \(K\) from both
trimmed cores. The trimmed cores are also separated by distance
at least \(K\). In fact, for prefixes of length \(j\), their
trimmed degrees are at most \(j-K\), and \(N\ge 2j-1\).
Assume in addition that \(N-\deg U-\deg V\ge K\), so the two
blocks of \(F\) have no cross terms at lags \(0,\ldots,K-1\).

For the still unknown coefficient polynomial \(R\), norm equality
then requires
\[
 [z^i]N(R)=[z^i]\big(N(U)+N(V)-N(A_0)-N(B_0)\big)=h_i,
 \qquad 0\le i<K.
\]
The symmetric matrix \((h_{|i-j|})_{0\le i,j<K}\) is the Gram
matrix of the first \(K\) shifts of the zero-extended coefficient
sequence of \(R\). It must be positive semidefinite. Rational
congruence elimination detects a negative pivot or a zero pivot
with a nonzero off-diagonal entry in its row. Either event
certifies that the corresponding leading matrix fails the test.

For each direction and sum, the replay checks every normalized
factor pair of \(UV\) within the square-sum budget. Except for
\((U,V)\) and \((V(0)V,V(0)U)\), each pair fails a Toeplitz test
of dimension at most ten. Reject a prefix when a failing pair
appears with enough trailing zeros for its specific test. The
following prefix lengths leave precisely the two allowed pairs,
each of which exhausts the square-sum budget. Every remaining
coefficient is thus zero, including any middle coefficient left
out by the two prefixes. This gives only \(F\) and its signed
reversal as normalized equal-norm polynomials.

| \(k\) | Square sum | Positive half length | Negative half length | Remaining \(r\) |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 22 | 21 | 21 | −32 to 33 |
| 3 | 26 | 38 | 38 | −65 to 67 |
| 4 | 24 | 27 | 28 | −44 to 45 |
| 5 | 22 | 28 | 32 | −51 to 47 |
| 6 | 18 | 24 | 22 | −30 to 39 |
| 7 | 18 | 23 | 23 | −31 to 37 |

For the positive half length \(m_+\) the tail starts at
\(r=2m_+-8\). For the negative half length \(m_-\) it starts at
\(r=k+7-2m_-\) and runs downward. The overlap has at most one
nonreciprocal irreducible factor, counted with multiplicity, in
each tail. Indeed, reversing one factor of a split into two
nonreciprocal factors would create a third equal-norm polynomial.
With two or more nonreciprocal irreducibles such a split always
exists. If removing each one separately left a reciprocal
complement, the reciprocal imbalance of the whole would equal
the contribution of each individual factor, which forces just one
nonreciprocal factor. The multiplier \(T\) is reciprocal up to a
monomial, so it does not change this deduction.

### Reciprocal factors

A nonzero common root of \(w,\bar w\) satisfies
\[
 H_k=d^4-\Delta^2 N(1+d z^k)=0,\qquad
 z^r=\frac{d^2}{\Delta(d+z^{-k})}.
\]
This follows by multiplying the two overlap equations. At a
common root the denominator is nonzero: if it vanished, then
\(d=0\), in which case it equals \(z^{-k}\).

The replay factors \(H_k\) over the integers after a monomial
shift. Its extreme coefficients have magnitude one, as do
those of every primitive irreducible factor. The test recognizes
torsion factors of degree \(e\) by checking powers through
\(2e^2\), since \(\varphi(n)^2/n\ge 1/2\). For every other
factor, Kronecker's theorem gives an exterior conjugate.
The [fixed-pair power test](fold-seven-gap-three-two-finite-search/fixed-pair.md)
uses rigorously enclosed moduli to bound the integer power and
then checks equality in the exact quotient field. It finds no
power for any noncyclotomic factor of \(H_k\) in this range.
The only possible cyclotomic factor of \(w\) is the simple
\(\Phi_7\), by the [cyclotomic classification](fold-seven-gap-three-two-affine-exceptions.md).
Consequently the tail factor lists give only a unit coordinate
or a coordinate associate to \(\Phi_7\), both already excluded.

## Finite intervals and replay

The six intervals contain 527 pairs. The
[exact overlap and complementary norm screen](fold-seven-gap-three-two-finite-search.md)
finds 12 both-nonunit assignments after discarding the pure
seventh-factor cases. Six fail the third-root test, four fail
the minus-one test, and two fail the global Laurent norm test.
No assignment remains. The unit-coordinate and seventh-factor
proofs apply to the intervals as well as to the tails.

Run from the repository root with Python, `python-flint`, and
`SymPy`.

```sh
python3 -B notes/fold-seven-gap-three-two-small-phase-sums/check.py
```

This is a paper reduction verified by exact external arithmetic.
It excludes the six positive sums and their negatives without
bounding either arbitrary arc. The general phase problem and
the Burau faithfulness challenge remain open.
