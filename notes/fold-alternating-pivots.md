# Alternating complementary pivots

Consider a reduced stable path of odd length with signs alternating
from \(+\) to \(+\), whose successive interior labels are nonzero
complementary powers \(a^{m_1},c^{m_2},a^{m_3},c^{m_4},\ldots\).
Here \(c=b^{-1}ab\), so each label avoids the associated subgroup
at its reversal. Inversion of all stable signs gives the other
orientation by the integral frame involution.
[Signed-height and path criteria](fold-third-pairing-path.md)

There are an even number \(N\ge2\) of pivots. Put
\(\lambda=-t\), \(s=t+t^{-1}\), \(p=s-1\), \(q=1-t\), and
\(\ell=s(1-t^{-1})\). With zero-based coordinate indices, group
the word as
\[
(b a^{m_1}b^{-1})c^{m_2}(b a^{m_3}b^{-1})c^{m_4}\cdots b.
\]
The rightmost \(b\) sends \(e_0\) to \(e_1\). After removing it
the pairing is entry \((0,1)\) of an alternating matrix product.
For odd \(j\) put \(i_j=0\), \(u_j=-m_j\), and for even \(j\)
put \(i_j=1\), \(u_j=m_j\). Factor \(j\) multiplies the
outer coordinate \(1-i_j\) by \(\lambda^{u_j}\). On the active
coordinates \(i_j,2\) it is
\[
E\operatorname{diag}(\lambda^{-u_j},1)E,\qquad
E=\begin{pmatrix}p&\ell\\q&-p\end{pmatrix}.
\]
Indeed \(b\) acts by the swap times \(E\) in coordinates \(1,2\).
Conjugating the diagonal matrix of \(a\) gives the claimed
two active blocks. Write \(g_j=\lambda^{-u_j}-1\). The active
block is exactly
\[
T_j=\begin{pmatrix}
  1+p^2g_j & p\ell g_j\\
  pqg_j & 1+\ell qg_j
\end{pmatrix}
\]
because \(E^2=1\).

## Exact expansion and leading degree

Expand each factor as the sum of its active block and its outer
diagonal entry. Both endpoints have to be active and no two
outer factors can be adjacent because their supported axes are
different. Choose any independent subset \(J\) of the interior
positions \(2,\ldots,N-1\) for the outer factors. The product
has a unique intermediate coordinate across every boundary.
Between two active blocks the shared coordinate is \(2\).
At an outer block it is the active axis of either neighbor.
The resulting scalar term is
\(\prod_{j\in J}\lambda^{u_j}\) times one entry of \(T_j\)
for every \(j\notin J\). The row uses the active axis if
\(j=1\) or \(j-1\in J\), and the column uses the active axis
if \(j=N\) or \(j+1\in J\). Other entries use coordinate \(2\).
Summing over \(J\) gives the exact pairing.

All four entries of \(T_j\) have degree
\(2+\max(-u_j,0)\) at infinity because \(u_j\ne0\).
Thus a highest-degree subset can use outer indices only where
\(u_j\ge2\). Such an index changes the degree by \(u_j-2\).
Let \(M\) be the maximum weight of an independent subset of
these eligible positions with those weights. An upper bound on
degree is \(D=2N+\sum_j\max(-u_j,0)+M\).

The leading coefficients of \(p,\ell,q\) are respectively
\(1,1,-1\). The sign on the leading coefficient of an active
entry is the sign of the leading coefficient of \(g_j\),
with an extra minus on row \(2\). The number of those rows
is \(N-1-2|J|\), of fixed parity. For \(u_j\ge2\), the
leading sign of \(g_j\) is minus and the sign of its outer
phase is \((-1)^{u_j}\). Relative to the all-active term,
a subset of weight \(M\) therefore contributes sign
\((-1)^{M+|J|}\). Up to the all-active sign the coefficient
at degree \(D\) is exactly
\[
(-1)^M\sum_{J\text{ of weight }M}(-1)^{|J|}.
\]
It can be calculated by scanning the path with two states
that record whether the preceding position was in \(J\).
Keep the maximum weight in each state and add the signed
counts in ties.

Laurent inversion conjugated by \(\operatorname{diag}(1,1,-t)\)
fixes the stable matrix and sends \(a\) to \(a^{-1}\).
The two axial coordinates are unchanged by this conjugation.
The same formula with every \(u_j\) negated gives the lower
extreme. A nonzero coefficient at either bound excludes
the path. In particular, if the positive eligible exponents
are all odd, their weights are all odd, so \(|J|\equiv M\)
for all maximizing sets. Their signs agree and the upper
coefficient is nonzero. Applying inversion, a zero requires
both a positive even and a negative even interior \(u_j\).
This excludes the all-odd family for arbitrary lengths and
arbitrary magnitudes.

## Quadratic coefficient and simultaneous cancellation

Use \(t=-e^x\) and conjugate the matrices to the basis whose
third vector is scaled by \(e^{x/2}\). In this basis the
stable matrix is even in \(x\), and the diagonal generator
is \(\exp(xD_0)\) where \(D_0=\operatorname{diag}(-1,1,0)\).
Write \(N_h=B(0)^hD_0B(0)^{-h}\). The expansion of a pivot
with height \(h=1\) or \(-1\) and exponent \(m\) begins with
\(I+xmN_h+x^2m^2N_h^2/2\). The \((0,1)\) entries of \(N_h\)
and \(N_h^2\) vanish. Of the four ordered two-pivot products,
only \(N_1N_{-1}\) has a nonzero \((0,1)\) entry, equal to
72 by integer multiplication. Hence the quadratic
coefficient of the pairing is
\[
-72\sum_{j<k:\,j\text{ odd},\,k\text{ even}} u_j u_k.
\]
Its value is also the quadratic coefficient in \(t+1\)
since the lower coefficients vanish.

The signed list \((1,2,-2,2,1,1)\) gives zero at both leading
bounds and in the quadratic coefficient. The exact pairing
has exponents from \(-18\) to \(12\) and 31 nonzero coefficients.
Thus the three tests together leave some alternating paths.

These are paper arguments. The independent exact replay checks
the expansion, both leading coefficients, and the quadratic
coefficient for 496 paths, along with the simultaneous-cancellation
example.

```sh
python3 -B notes/fold-alternating-pivots.py
```
