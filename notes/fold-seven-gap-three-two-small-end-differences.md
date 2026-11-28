# Small end differences in the seven-gap three/two split

In the [three/two connector split](fold-seven-gap-three-two-finite-search.md),
take the difference \(r=a_1-a_3\) of the outer phases of the
three-arc connector. If \(2\le |r|\le7\), there is no identity
square for any short-connector difference \(c=c_1-c_2\) and
any lengths and powers in the two multiple-reflection arcs.
Simultaneous phase reversal lets us take \(r>0\).

Use \(p=d^2-d\Delta z^r\), \(q=\Delta z^c\), and
\(w=\bar q-p\) in the usual normalized frame.
An identity square gives \(a\bar b=w\) for the first
coordinates of the transported norm-two axis. The
[unit-coordinate exclusion](fold-seven-gap-three-two-unit-axis.md)
covers every splitting with a unit. The only possible cyclotomic
factor is simple \(\Phi_7\), and the
[seventh-root norm test](fold-seven-gap-three-two-affine-exceptions/seventh-factor.md)
excludes a coordinate associate to it.

## Reciprocals for a fixed end difference

If \(w,\bar w\) vanish at \(\alpha\ne0\), then
\[
 (N(p)-\Delta^2)(\alpha)=0,\qquad
 \alpha^{-c}=p(\alpha)/\Delta(\alpha).
\]
A common root has \(\Delta\ne0\), since otherwise \(w=-d^2=-1\).
For \(r\ge2\) the outer coefficients of \(N(p)-\Delta^2\)
have magnitude one: \(p\) has support endpoints \(-2,r+3\)
with coefficients of magnitude one, and
\(\Delta^2\) has degree four. The reciprocal polynomial
converted to ordinary degree is monic up to sign and has
constant of magnitude one. Each noncyclotomic irreducible
factor has a complex root of modulus greater than one.
Indeed an irreducible factor is monic up to sign with
constant of magnitude one, so if all its roots had
modulus at most one, Kronecker's theorem would make it
cyclotomic.

The replay factors this fixed Laurent polynomial for each
\(r=2,\ldots,7\). There is one noncyclotomic factor in each,
of degrees \(14,16,18,20,22,18\), respectively. The
[exact power test](fold-seven-gap-three-two-finite-search/fixed-pair.md)
in that factor's number field finds no equality
\(z^{-c}=p/\Delta\) for any \(c\in\mathbb Z\).
Thus no noncyclotomic factor can occur with its reversal.

## A norm prefix with an autocorrelation test

Multiply \(w\) by \((z-1)^2\), and normalize its exponents to
make it an ordinary polynomial of degree \(N\).
For each fixed \(r\), when \(|c|\) is sufficiently large,
the result consists of two disjoint blocks
\[
 F=z^N\bar U+V .
\]
For \(c\) large and positive, \(U\) is the reversal of the
ordinary block \(-(z-1)^2p\), and \(V\) is the ordinary block
\((z-1)^2\Delta\); shifts put each block's constant at
degree zero. For \(c\) large and negative, the order
reverses. In the positive direction \(N=c+r+7\), and in
the negative direction \(N=-c+6\).

Suppose \(Y\bar Y=F\bar F\). Rescale \(Y\) by a signed monomial
to have degree \(N\), nonzero constant, and leading coefficient
one. Its other endpoint is a sign fixed by the norm.
Write it as \(z^N\bar A+B\), with its lower and upper
coefficients in separate halves, assigning a possible middle
coefficient to either half. For \(\ell\le\lfloor(N+1)/2\rfloor\),
the first \(\ell\) coefficients of \(z^NY\bar Y\) come from
\(AB\), so \(AB\equiv UV\bmod z^\ell\). The coefficient square
sum of \(A,B\) equals that of \(F\).

The replay enumerates prefixes using this congruence and the
coefficient square budget. In each step, the two next
coefficients satisfy one linear equation, since the endpoint
coefficients are signs. A further exclusion uses the local
coefficients of the norm.

Suppose trimmed prefixes \(a,b\) have the exact product
\(ab=UV\). Define the reciprocal Laurent polynomial
\[
 h=N(U)+N(V)-N(a)-N(b).
\]
If the prefixes have at least \(K-1\) common trailing zeros,
then, for any completion \(Y\), the first \(K\) lags of \(h\)
must be the autocorrelation of the unknown middle
coefficients. Indeed their first possible exponents are at
least \(K\) away from the known lower and upper support.
The two known pieces are also at least \(K\) apart at the
degrees where we apply this check. The original blocks
are at least \(K\) apart there too. Thus no cross term can
affect these low lags.

For an integral Laurent polynomial \(\sum_j t_j z^j\),
its lag \(i\) is \(\sum_j t_jt_{j+i}\). The first \(K\)
lags give a positive semidefinite Toeplitz matrix, since
this is the Gram matrix of \(K\) successive shifts of
\((t_j)_j\). Consequently if the matrix from
\(h_0,\ldots,h_{K-1}\) fails to be positive semidefinite,
the prefix cannot be extended across the quiet interval.
The checker finds such a size \(K\) for every factored
\(ab=UV\) within the budget except \((U,V)\) and its swapped
pair, each with the prescribed overall sign. All
nonpositive-semidefinite certificates use rational
symmetric elimination. A negative pivot proves failure.
A zero pivot with a nonzero off-diagonal entry gives a
negative principal minor of size two in the corresponding
Schur complement.

Using this additional exclusion, only the expected two
prefixes survive at the following lengths. A length \(m\)
applies when \(N\ge2m-1\). The replay also checks that
this bound keeps the original blocks apart for every tested
lag.

| \(r\) | \(c>0\) prefix length | \(c<0\) prefix length |
| ---: | ---: | ---: |
| 2 | 34 | 33 |
| 3 | 40 | 38 |
| 4 | 35 | 38 |
| 5 | 51 | 58 |
| 6 | 35 | 27 |
| 7 | 33 | 25 |

The surviving prefixes use the whole coefficient weight,
so there are no additional coefficients. Hence every
same-norm polynomial is associated to \(F\) or its reversal.
If \(w\) had two nonreciprocal irreducible factors, reversing
just one in a factorization of \(F\) would preserve the norm
and give neither result, since there are no pairs of distinct
reversed noncyclotomic factors. This gives a single
nonreciprocal factor, with the possible reciprocal
\(\Phi_7\). The unit and seventh-factor axis exclusions now
apply.

## Finite residuals

The two prefix cutoffs take effect by \(|c|=110\) in every
row. The replay also checks all \(6\cdot221=1,326\) pairs
in the remaining box with the exact overlap and norm tests.
Every pair is excluded. This covers the full unbounded
short-connector phase and both arbitrary arcs.

The arguments use paper deductions, exact integer factorization,
rational Toeplitz elimination, and certified algebraic power
comparisons outside Lean. The checker uses the dependencies
of the finite-search replay.

    python3 -B notes/fold-seven-gap-three-two-small-end-differences/check.py
