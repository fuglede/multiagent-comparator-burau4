# Interior rank-one residual blocks

The [mixed-run decomposition](exterior-mixed-square-runs.md) can
include more negative unit turns and extra weights. The new blocks
act by rank one on the leading residual pair. Their use is decided
by two integers carried through the product.

In the weighted frame \((X,Y,W=tZ)\), let \((y,w)\) denote the
constant residual pair after removing the common power of \(t\).
Write \(p=3m+r\), \(0\le r<3\), and put
\[
 A=\begin{pmatrix}1&1\\-1&0\end{pmatrix},\qquad
 g_J=(2m+r-1)y^2-2yw,\qquad
 g_H=(2m+\mathbf 1_{r>0})y^2-2yw .
\]
The following blocks can be used alongside the earlier three
block types. The products in the first column are in matrix order.
All require \(y\ne0\) at entry.

| Block | Further condition | Output constant pair, up to sign | Scale \(S_b\) | Common exponent \(R_b\) | Output area |
| --- | --- | --- | --- | --- | --- |
| \(M^p J\) | \(g_J\ge0\) | \(A^p(0,y)^{\mathsf T}\) | \(2p+1\) | \(3p+1\) | \(g_J\) |
| \(M^p H\) | \(g_H\ge0\) | \(A^p(y,0)^{\mathsf T}\) | \(2p+1\) | \(3p+1\) | \(g_H\) |
| \(JM^pJ\) | \(p\equiv2\pmod3\) | \((0,y)\) | \(2p+2\) | \(3p+2\) | \(y^2\) |
| \(MJM^pJ\) | \(p\equiv1\pmod3\) | \((y,0)\) | \(2p+4\) | \(3p+5\) | \(0\) |

All leading-pair tests are homogeneous. A nonzero leading pair
stays nonzero through each usable block. The earlier blocks act on
that pair by their displayed unimodular matrices and preserve
nonnegative area. They still have \(S_b=2N_b\) and \(R_b=3N_b\)
for their former weight \(N_b\). Single units and extra weights in
the new table have cost \(R_b-S_b=p\).

## Calculation of the rank-one steps

After taking out \(t\) from the moving residual matrix of \(J\),
its first jet is
\[
 L(t)=\begin{pmatrix}t&t\\1&-t\end{pmatrix}+O(t^2).
\]
It sends the leading pair to \((0,y)\) and makes the first
linear coefficient \(y+w\). The resulting area is \(-y^2-2yw\).
The corresponding matrix of \(H\) after extracting \(t\) is
\[
 \begin{pmatrix}1+\alpha t&0\\0&-t\end{pmatrix}+O(t^2).
\]
Its constant pair is \((y,0)\), with second linear coefficient
\(-w\), and area \(-2yw\) for either value of \(\alpha\).

A square residual step has leading action \(A\) and area gain
\((y+w)^2\). On a vertical axis vector the first three gains
are \(y^2,y^2,0\), where \(y\) is its surviving coefficient.
On a horizontal axis vector they are \(y^2,0,y^2\).
Each triple returns to the same axis up to sign. Adding these
gains proves the formulas for \(M^pJ\) and \(M^pH\).

For two units, the first \(J\) gives leading pair \((0,y)\).
If \(p=3m+2\), the square run gives \(\pm(y,-y)\). The next
\(J\) sends this to \(\pm(0,y)\) and its new first linear
coefficient is zero, giving area \(y^2\). If \(p=3m+1\),
the square run gives \(\pm(y,0)\). The next \(J\) then gives
vertical constant \(\pm y\) and first linear coefficient
equal to that constant. This is the interior cancellation in the
mixed-run notes, with area \(-y^2\). One more square adds
\(y^2\) and sends the pair to \(\pm(y,0)\), restoring area zero.
All these leading pairs survive at the common residual order
in the table, since \(y\ne0\) at entry.

## Starting the residue-two pair with a vertical residual

The longer block \(M^4 JM^p J\), with \(p\equiv2\pmod3\), works
on either leading direction if the input area is nonnegative.
Its scale is \(2p+10\). When the incoming first constant is nonzero,
it extracts \(3p+14\) degrees and gives nonzero horizontal
constant with area \(4y^2\), by the residue-two pair followed
by four square gains.

When the incoming constants are \((0,w)\) with \(w\ne0\), write
\(y_1\) for the first linear coefficient. After the first \(J\)
one extra factor of \(t\) is removed. The new leading pair is
\((w,d)\), where \(d=y_1-w\ne0\) by nonnegative area.
The \(p\) squares give \(\pm(d,-y_1)\). This first entry is
nonzero, so the second \(J\) uses its usual extracted degree.
Applying the area formula for a unit and four squares to
\((d,-y_1)\) gives
\[
  2d^2+2d y_1
    =\mathcal A_{\rm in}+(2y_1-w)^2 .
\]
The final leading pair is \(\pm(d,0)\), at common order
\(3p+15\). The block therefore applies to a vertical input
without any further coefficient tests. For the next block one
can use \((1,0)\) as the outgoing direction, since subsequent
tests are homogeneous.

For a terminal segment, one final square suffices. The block
\(MJM^pJ\) with \(p\equiv2\pmod3\) sends the last vertical pair
to a nonzero horizontal pair by one application of \(A\).
Its scale is \(2p+4\) and the common order is \(3p+5\) for a nonzero
incoming first constant, or \(3p+6\) for a vertical input.
There is no additional recovery square \(Q\) at the end.

## Padding and composition

Let \(V\) be a nonempty product of the blocks described here and
the earlier blocks. Use a positive word \(U\) and any left \(Q^s\) as in the
[positive padding criterion](exterior-unit-padding.md), with
the same padding count \(P\). Start the constant pair computation
at \((1,0)\) when \(U\) ends in action order with \(H\) or \(Q\),
and at \((1,-1)\) when it ends with \(K\). Apply the constant maps
in action order and require the block conditions along this
computation. For the longer residue-two block, choose the
exponent by the incoming first constant. Sum these scales and
common exponents to get \(S=\sum_b S_b\) and \(R=\sum_b R_b\).
If the final first residual constant is zero, require \(s\ge1\)
and put \(\epsilon=1\). A nonzero first residual constant gives
\(\epsilon=0\).

The pair valuation drop of \(Q^s V U\) is at least
\[
     P+S-R-\epsilon,
\]
and the factor preserves the normalized state even with a negative
bound. After padding ending in \(H\) or \(Q\), either the initial
first constant survives all core steps, or the lifted constant
pair is the one in the computation and starts with nonnegative
area. Each usable block preserves this property or supplies
nonnegative area from the table.

For padding ending in \(K\), use \(a,c\) for the constants
immediately before that operator. When \(a=0\), the normalized
first coordinate after \(K\) has nonzero constant. This survives
the core, so the lower bound holds even though the final \(K\)
contributed zero drop, since \(R\ge1\). When \(a\ne0\), \(K\)
contributes one drop. If the first primitive core step is \(B\)
or \(A_J\), its first linear coefficient is \(\pm(a-c)\).
When that vanishes, the residual begins with area \(a^2\).
If the first step is \(F\), its first linear coefficient is
\(c\). When that vanishes, the first block is either an earlier
weighted pair, which restores area by the positive padding proof,
or the \(M^pH\) type, which restores area by its table condition.
When the first linear coefficient survives, the first coordinate
keeps order one through the core as before.

In the remaining cases the residual after extracting \(t^R\)
has a nonzero leading pair and nonnegative area. A nonzero first
entry gives the bound \(R\) on scaled loss. If the first entry
vanishes, the area inequality gives the same recovery at
loss at most \(R+1\) with the first left \(Q\).
The pole bound uses \(W=q_W X+R_W\) with \(q_W\) divisible by
\(t\), or the third row of the recovering \(Q\). Thus the
normalization and loss argument also works with rank-one blocks.
One may sum the signed lower bounds around a cyclic product,
using a strict improvement from the seed if the sum is zero.

For the residue-one block, the vertical case needs more input
coefficients. The residual vectors \((0,1)\) and \((t^2,1)\)
have the same initial constant and linear coefficients and both
have area one. In the exact moving residual of \(MJMJ\), after
extracting \(t^{10}\), they give respectively \((-1,1)\) with
area three and \((0,1)\) with area minus one. The first two input
coefficients alone therefore cannot determine the new leading
direction or guarantee area recovery in this case.

## Checks

Lean verifies the area formulas, the output pairs for both
paired-unit residues, and recovery from a vertical residual.
The Laurent conversion is a paper
argument. The exact replay checks the formulas on short powers,
forces loss of the first pivot in the regular and recovering
cases, and checks a product using both new paired-unit residues.

~~~sh
python3 -B notes/exterior-rank-one-gaps.py
lake build +Proofs.ExteriorRankOneGaps
lake env leanchecker Proofs.ExteriorRankOneGaps
~~~
