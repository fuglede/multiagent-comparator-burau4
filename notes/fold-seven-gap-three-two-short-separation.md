# A smaller separation bound for the three overlap blocks

Use the [three-block normalization](fold-seven-gap-three-two-separated-blocks.md)
for \(F=(z-1)^2w\) in the seven-gap three/two split. Its three
coefficient blocks are
\[
 C=-(z^3-1)^2,\qquad D=-(z^2-1)^2(z^2+1),\qquad E=-\Phi_3D.
\]
A separation of 128 between every pair of support intervals now
suffices for norm rigidity. The order-dependent bounds are 128
for outer blocks \(C,D\), 29 for \(C,E\), and 47 for \(D,E\).
The intervals are \([-2,4],[-c-2,-c+4],[r-3,r+5]\), respectively.
In particular, \(\min(|r|,|c|,|r+c|)\ge135\) implies the bound
for every ordering.

## Recover the middle from lags through nine

Let \(M\) be one of the three blocks, and let \(T\) be an integral
Laurent polynomial with the same norm coefficients at lags
\(0,1,\ldots,K\). Ignore translations and choose the sign of \(T\)
so that its first coefficient is positive. Its ordered nonzero
coefficients form a finite list with prescribed square sum, given
by lag zero. The differences between successive exponents are
positive integers. To compute lags through \(K\), any difference
larger than \(K\) can be represented by \(K+1\), since no exponent
pair straddling that gap contributes to those lags.

The exact C++ replay enumerates every ordered coefficient list
with the required square sum. It first chooses the positions of
unit gaps and checks lag one. There are no contributions to lag
one from nonconsecutive support positions. For each surviving
choice, it enumerates gaps of sizes \(2,\ldots,K+1\) at all other
positions and checks the complete lag vector. Each compatible
list and gap vector is asserted to equal that of \(M\), with
first coefficient positive.

| Middle block | Square sum | Last lag \(K\) | Lists and gap vectors tested after lag one | Compatible |
| --- | ---: | ---: | ---: | ---: |
| \(C\) | 6 | 9 | 2,007,722 | 1 |
| \(D\) | 4 | 8 | 4,193 | 1 |
| \(E\) | 10 | 6 | 150,646 | 1 |

The unique outputs use no gap represented by \(K+1\). Thus the
original \(T\) is a signed Laurent translate of \(M\).

## Exhaust the outer prefixes

For either outer ordering, write \(F=V+z^uM+z^N\bar U\), with
\(U,V\) listed from their respective endpoints. All three blocks
are ordinary reciprocal polynomials. Let \(m\) be the claimed
separation bound for the chosen outer pair. If every pair of
support intervals has distance at least \(m\), then \(N\ge2m\).
The first \(m\) coefficients of \(z^NF\bar F\) come solely from
the outer cross term and equal those of \(UV\), since any other
exponent difference has magnitude at most \(N-m\).

A Laurent polynomial \(Y\) of this norm can be normalized to
ordinary degree \(N\) with leading coefficient one and constant
term the sign \(U(0)V(0)\). Its total coefficient square sum is
20. Take the first \(m\) coefficients from both endpoints and
call these prefixes \(A,B\). Then \(AB\equiv UV\pmod{z^m}\).
The Python replay enumerates this congruence from degree zero
onward. At every step it enumerates all next coefficients in
\(A\) within the remaining square sum and determines the next
coefficient of \(B\) from the product equation.

The replay distinguishes exact factorizations \(ab=UV\) among
trimmed current prefixes, using the factorization of \(UV\) in
\(\mathbb Z[z]\). If \(a,b\) are neither the expected normalized
pair nor its swap, the earlier
[Toeplitz test](fold-seven-gap-three-two-separated-blocks.md#recover-the-outer-blocks-of-any-same-norm-polynomial)
supplies a failing matrix for the lag difference between
\(N(U)+N(V)+N(M)\) and \(N(a)+N(b)\). A common trailing run of
at least \(K'-1\) zeros allows the test of size \(K'\) to reject
that prefix. The smallest tested interval separation exceeds
\(K'-1\) in each relevant outer order. For prefixes of length
\(j\le m\), the trimmed parts end at degree at most \(j-K'\),
so the two known parts are separated from the unobserved
coefficients and from each other at all tested lags.

If the trimmed parts form an expected normalized pair instead,
\(K\) common trailing zeros give the unobserved middle the
same lags as \(M\) through \(K\). The preceding exact enumeration
recovers the middle up to signed translation. The
[positive-lag cross-term identity](fold-seven-gap-three-two-separated-blocks.md#pin-the-middle-position)
then fixes the position and sign. At this point the prefix
already proves that any completion has the desired form.

All prefixes either fail the Toeplitz test or prove the desired
form by the following lengths. It suffices to check one
orientation per pair, since swapping \(A,B\) and multiplying
both by their common required endpoint sign preserves the
product, square sum, and autocorrelation tests.

| Outer blocks | Middle block | Prefix length |
| --- | --- | ---: |
| \(C,D\) | \(E\) | 128 |
| \(C,E\) | \(D\) | 29 |
| \(D,E\) | \(C\) | 47 |

Thus every Laurent polynomial with the norm of \(F\) is a signed
translate of \(F\) or its reversal under the stated separation.
The [previous factor argument](fold-seven-gap-three-two-separated-blocks.md#pin-the-middle-position)
then bounds the nonreciprocal part of \(w\) to at most one
irreducible factor of multiplicity one. The
[separate reciprocal result](fold-seven-gap-three-two-reciprocal-bound.md)
controls noncyclotomic reciprocal factors. This proof reduces
the part of the phase plane requiring other methods.

## Replay

Run from the repository root with a C++17 compiler, Python,
`python-flint`, and `SymPy`.

```sh
g++ -std=c++17 -O2 notes/fold-seven-gap-three-two-short-separation/middle_lags.cpp -o /tmp/burau4-middle-lags
/tmp/burau4-middle-lags
python3 -B notes/fold-seven-gap-three-two-short-separation/check.py
```

The argument is a paper proof supported by exact finite
enumerations outside Lean.
