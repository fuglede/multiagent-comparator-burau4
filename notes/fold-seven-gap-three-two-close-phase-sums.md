# The remaining close phase-sum strip in the seven-gap overlap

In the [normalized seven-gap three/two split](fold-seven-gap-three-two-unit-axis.md),
write \(r=a_1-a_3\) for the outer phase difference of the three-arc
connector and \(c=c_1-c_2\) for the other connector. Put \(k=r+c\).
There is no identity square when \(8\le |k|\le 134\), with the other
simple phases and both arbitrary arcs unrestricted. Simultaneous
[phase reversal](fold-seven-gap-three-two-finite-search.md)
allows us to take \(k>0\).

An identity square requires integral Laurent axis coordinates
\(a,b\) with \(a\bar b=w\), where
\[
 w=\Delta z^{-c}+d\Delta z^r-d^2,\quad d=-1-z-z^{-1},\quad
 \Delta=1-d^2.
\]
The [unit-coordinate argument](fold-seven-gap-three-two-unit-axis.md)
and the [seventh-factor argument](fold-seven-gap-three-two-affine-exceptions/seventh-factor.md)
exclude the cases where a coordinate is a unit or an associate of
\(\Phi_7\), respectively.

## Reduce the two phase tails to finite prefixes

Use \(T=(z-1)^2\) and the [three coefficient blocks](fold-seven-gap-three-two-short-separation.md)
\(C=-(z^3-1)^2\), \(D=-(z^2-1)^2(z^2+1)\), and \(E=-\Phi_3D\).
Then
\[
 z^2Tw=z^{r-k} P_k+C,\qquad P_k=z^{k-1}E+D.
\]
The degree of \(P_k\) is \(k+7\), and its constant is \(-1\).
In each sufficiently large phase tail, use the two-block
ordinary representative \(F=z^N\bar U+V\) of \(Tw\), with
\(A^\vee=z^{\deg A}\bar A\).

| Direction | Degree \(N\) | \(U\) | \(V\) |
| --- | ---: | --- | --- |
| Positive | \(r+7\) | \(P_k^\vee\) | \(C\) |
| Negative | \(-r+k+6\) | \(-P_k\) | \(-C\) |

In the negative direction this follows by reversing the variable
and shifting so that \(-C\) starts at degree zero. Both representatives
have leading coefficient one and constant term a sign. For every
\(k\) tested, the disjoint two-block coefficient square sum is 20.
The separate \(D,E\) blocks in \(P_k\) have no overlap for \(k\ge8\).

For the positive direction with \(k\ge36\), the sharper
[separated-block result](fold-seven-gap-three-two-short-separation.md)
handles the tail directly. For \(r\ge k+35\), the original intervals
appear in order \(C,D,E\), and all their pairwise distances are at
least 29. In particular the \(C,D\) distance is \(r-k-6\) and the
\(D,E\) distance is \(k-7\). For positive tails with \(8\le k<36\),
and for every negative tail, the following finite prefix search
proves Laurent norm uniqueness up to signed shift and reversal.

Normalize a polynomial \(Y\) with \(N(Y)=N(F)\) to lead with one,
where \(N(Y)=Y\bar Y\) is the Laurent norm. Its degree and constant
are fixed by the extreme norm coefficient. The first \(m\)
coefficients of each end satisfy the prefix congruence
\(AB\equiv UV\pmod{z^m}\). This uses \(N\ge2m-1\) and
\(N-m\ge k+7\). The first condition gives disjoint ends. The
second keeps the relevant high lags beyond the widths of both
blocks of \(F\), so only their cross term contributes to
these lags.

Enumerate the congruence one coefficient at a time, with budget
20. Each choice for the next high-end coefficient determines the
other from the product because both constant coefficients are signs.
The sparse C++ replay stores the nonzero terms of each prefix and
updates the required product coefficient by integer convolution.

There are three ways to finish a branch early.

- If the trimmed prefixes equal the normalized pair \((U,V)\)
  or its normalized swap, the full square sum has been used.
  Any completion equals \(F\) or its signed reversal.
- Every other exact factor pair of \(UV\) within budget has
  a failing rational Toeplitz test of size at most 48 for
  \(N(U)+N(V)-N(A)-N(B)\). If a test has size \(K\), reject
  once its trimmed pair is followed by \(K-1\) common zeros.
  As in the [separated-block proof](fold-seven-gap-three-two-short-separation.md#exhaust-the-outer-prefixes),
  the unexamined part would otherwise have those low lags as its
  autocorrelation, which gives a positive semidefinite matrix.
- In the negative direction with \(k\ge55\), also use the exact
  three-block tests with endpoints \(-D,-C\) and middle \(-E\).
  Indeed \(F=-C-z^{-r-1}E-z^{-r+k}D\), so the \(D,E\) distance
  is \(k-7\ge48\). The \(C,E\) distance is \(-r-7\), at least
  48 in every tested tail. The low lags of \(F\) are now those
  of the three separate block norms through lag 47. A wrong
  exact endpoint pair with enough trailing zeros fails the
  corresponding Toeplitz test. For a correct exact endpoint
  pair, six common trailing zeros isolate the middle through
  lag six. The [short middle certificate](fold-seven-gap-three-two-short-separation.md#recover-the-middle-from-lags-through-nine)
  determines the middle up to signed translation, and the
  [cross-term identity](fold-seven-gap-three-two-separated-blocks.md#pin-the-middle-position)
  fixes that translation and sign.

All prefix searches exhaust the remaining branches. If a search
finishes at length \(m\), take the positive tail to start at
\(\max(2m-8,k+m,k+54)\) and the negative tail to start at
\(\min(k+7-2m,-m-1,-55)\) and run downward. These conservative
choices ensure both high-lag conditions and a gap of at least 48
between the two blocks for every low-lag test. The proof uses one
positive search for each \(k<36\) and one negative search for each
\(8\le k\le134\), 155 searches in total.

The resulting same-norm uniqueness leaves at most one
nonreciprocal irreducible factor of \(w\), with multiplicity one,
by the [factor reversal argument](fold-seven-gap-three-two-separated-blocks.md#pin-the-middle-position).

## Exclude reciprocal factors of each fixed sum

A nonzero reciprocal common root of \(w,\bar w\) must satisfy
\[
 H_k=d^4-\Delta^2N(1+d z^k)=0,\qquad
 z^r=\frac{d^2}{\Delta(d+z^{-k})}.
\]
The first equation follows by multiplying the two overlap equations.
If the denominator in the second equation vanished at a common
root, the overlap would give \(d=0\), where the denominator is
\(z^{-k}\), a contradiction.

Factor the monomial-normalized \(H_k\) over the integers. Its
constant and leading coefficients have magnitude one. For each
irreducible factor other than \(\Phi_7\), the replay finds a
prime \(p<350\) and a nonzero linear root \(x\) of that factor
modulo \(p\). The denominator is nonzero at \(x\) and the required
right side is outside the subgroup generated by \(x\) in
\(\mathbb F_p^\times\). To see why this is conclusive, clear the
denominator in the power equation and multiply by a monomial to
remove all negative exponents. The integer primitive irreducible
factor would divide the resulting integer polynomial. Reduction
modulo \(p\) and evaluation at \(x\) would therefore give the
required power, even when \(r<0\), since \(x\ne0\). The subgroup
test rules it out for every integer \(r\).

Thus the only possible reciprocal factor of \(w\) is the simple
\(\Phi_7\), already covered by the seventh-factor proof. In each
tail every factorization of \(w\) has at least one coordinate of
the excluded unit or pure seventh-factor form.

## Finite remainder and replay

The gap between the tails contains 30,168 phase pairs. The
[exact finite overlap screen](fold-seven-gap-three-two-finite-search.md)
finds 1,226 pure seventh-factor assignments and two remaining
both-nonunit assignments. The latter occur at \((r,c)=(9,3)\),
and both fail the third-root norm test. This excludes the entire
strip without bounds on the two arbitrary arcs.

Run from the repository root with C++17, Python, `python-flint`,
and `SymPy`.

```sh
g++ -std=c++17 -O3 notes/fold-seven-gap-three-two-close-phase-sums/prefixes.cpp -o /tmp/burau4-close-prefixes
python3 -B notes/fold-seven-gap-three-two-close-phase-sums/check.py /tmp/burau4-close-prefixes
```

The arguments use paper deductions and exact external replays.
This covers the remaining close phase sums below the uniform
separation threshold. The general reciprocal phase problem
outside this strip requires a separate argument.
