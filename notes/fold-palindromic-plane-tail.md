# Signed height of an involutive odd tail

Use the normalized reflection frame with folding generators \(A,B\)
and swap \(S\), and write an odd tail as \(V=W(w)S\). Let \(Y\) be
the signed exponent of \(b\) in \(w\). At \(t=-1\), \(A=I\) and the
matrix of \(B^Y\) is
\[
\begin{pmatrix}
1-Y^2&-2Y-Y^2&-2Y-2Y^2\\
2Y-Y^2&1-Y^2&2Y-2Y^2\\
Y^2-Y&Y^2+Y&1+2Y^2
\end{pmatrix}.
\]
The matrices add their parameters under multiplication and the
parameter-zero matrix is the identity. This proves the formula for
all signed exponents and every tail spelling by the free-group
universal property.

The last two coordinates of \(V e_0\) at \(-1\) are \(1-Y^2\)
and \(Y^2+Y\). They vanish simultaneously exactly at \(Y=-1\).
At every other height, Laurent anisotropy makes their plane norm
nonzero over \(\mathbb Z[t,t^{-1}]\). If \(K\) is a determinant-one
plane isometry and \(V^2=(KV)^2=I\), the plane obstruction gives
\(K=I\) in this range. Lean verifies these deductions as
`odd_tail_plane_norm_ne_zero` and `identity_of_odd_tail` in the
[signed-height module](../Proofs/PalindromicTailHeight.lean).

## A derivative at height minus one

Write \(w=\prod_j b^{h_j}a^{m_j}b^{-h_j}\,b^{-1}\). Since
\(B^{-1}S\) fixes \(e_0\), the odd first column is the first column
of the product of the conjugated pivots. At \(-1\) each pivot is
the identity. Its derivative is \(m_j B(-1)^{h_j}
\operatorname{diag}(1,-1,0) B(-1)^{-h_j}\). The two plane entries of
the first column of this conjugated diagonal are
\(4h_j(1-h_j^2)\) and \(4h_j^3+3h_j^2-h_j\). Thus the derivative of
the sum of the two plane coordinates is
\[
3\sum_j m_j h_j(h_j+1).
\]
Any nonzero sum gives the same plane obstruction. For example, all
the nonzero \(m_j\) can have one sign, with at least one of their
heights outside \(\{-1,0\}\). This derivative is a paper deduction.
An independent replay checks it on 255 original Artin products. In
the original frame the third coordinate of the pivot product applied
to \(e_0\) is \(t\) times the sum of the normalized plane coordinates.

The reflection \(B^{-1}S\) itself has signed height \(-1\) and fixes
\(e_0\) over the Laurent ring. General mixed-sign tails with vanishing
weighted sum require further information.

```sh
lake build Proofs.PalindromicTailHeight
(ulimit -s unlimited && lake env leanchecker Proofs.PalindromicTailHeight)
python3 -B notes/fold-palindromic-plane-tail.py
lake env lean --stdin <<'LEAN'
import Proofs.PalindromicTailHeight
#print axioms Burau4.PalindromicTailHeight.odd_tail_plane_norm_ne_zero
#print axioms Burau4.PalindromicTailHeight.identity_of_odd_tail
LEAN
```
