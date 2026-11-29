# A common matrix for the rational transfers

Let \(z\) be the inverse Burau parameter and let \(k\) be the
negative-run index. Write \(\eta_k(z)\) and \(\xi_k(z)\) for the
two normalized row coefficients in the first column of a
rational transfer. The polynomial recurrence gives the exact
relations
\[
a=\frac1{1+z+z^2},\qquad b=\frac{1+z^2}{1+z+z^2},
\qquad c=z^{3k+2},\qquad
\eta_k=a+bc,\qquad \xi_k=b-zbc.
\]
The denominator \(1+z+z^2\) is positive over \(\mathbb Q\). The
normalized row evaluation requires \(z\ne-1\). Before dividing,
Lean checks the polynomial relation \(\xi+X\eta=1+X\) in both
row entries and the closed form of the first eta entry.

## Change of coordinates

Keep \(U,Y\) and replace \(V\) by \(W=bU-V\). This change of
coordinates is its own inverse. The transfer, with incoming
coupling \(r\), becomes
\[
\begin{pmatrix}
a&1&1\
b&0&-z\
ba&b-1&b
\end{pmatrix}\operatorname{diag}(1,r,c).
\]
The matrix on the left is constant across intervals. At \(z=-1/10\)
all its entries are nonnegative. In this specialization the variable
diagonal entries are \(-(-1)^k(1/10)^d\) and
\((-1)^k(1/10)^{3k+2}\), where \(d\) is the incoming cost.
Exactly one of those entries is negative. The same row identities also
give \(Y'+z(U'-V')=U\) in the original coordinates.

## Closed products

The constant coordinate change can be applied to every factor in a
finite product. For a closed interval list, identity of the Laurent
product forces the new product to be the scalar
\((-z)^{\sum_i(2k_i+1)}\) times the identity. Lean checks this implication
for arbitrary lists at both \(|z|=1/10\) specializations. Each incoming
coupling uses its actual predecessor in action order.
[Lean proof](../Proofs/ExteriorOddCommonTransfer.lean)

The smoke word repeats action-ordered magnitudes \(1,4,10\) with run
indices \(0,0,1\). Its incoming costs are \((10,-2,-2)\) in each block
and the two large couplings have opposite signs. Exact evaluation at
\(z=-1/10\) gives a nonzero entry in row 0, column 1 of the common-matrix
product. Lean transfers this check to the corresponding folded word.

## Verification

~~~sh
lake build +Proofs.ExteriorOddCommonTransfer
lake env leanchecker Proofs.ExteriorOddEndpointPolynomial
lake env leanchecker Proofs.ExteriorOddRationalPoint
lake env leanchecker Proofs.ExteriorOddCommonTransfer
python3 scripts/tasks lint
~~~

The build, kernel replays and cyclic folding check passed. The
exact identity, factorization and closed-product theorems use only
the three axioms permitted by Comparator.
