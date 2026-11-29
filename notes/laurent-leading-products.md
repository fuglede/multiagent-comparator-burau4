# Closed leading matrices and the odd-run inputs

The [leading-product module](../Proofs/LaurentLeadingProducts.lean)
relates regular polynomial matrices to the Laurent turn matrices.
Write $P$ for the polynomial matrix of a block, $M$ for its raw
Laurent matrix, $F,G$ for its incoming and outgoing frames, and
$t^d c(t)$ for its extracted scalar. The certificate is the integral
equation
\[
P F=t^d c(t) G M,\qquad d\ge 0.
\]
It composes with the preceding block by multiplying the polynomial
matrices and raw matrices in the same order, adding the scales,
and multiplying the regular scalar factors. The intermediate frame
is used via the two equations, so no inverse of it is required.

At a cyclic boundary take $F=G$ and $\det F\ne0$. If the total
scale is strictly positive and the composed polynomial matrix has
a nonzero constant part, the raw cyclic product differs from
identity. Indeed, identity in the integral equation would allow
cancellation of $F$ by its adjugate, forcing $P=t^dc(t)I$.
Inverting the Laurent parameter gives the same criterion at
infinity. The Lean theorem composes with the signed-syllable
transfer to detect the corresponding folding word whenever these
data have been proved.

The [odd-run frame module](../Proofs/ExteriorOddLaurentFrame.lean)
supplies the exact input identities in the original turn
coordinates. For $u=t^{-1}$ take
\[
F=\begin{pmatrix}1&t^2&0\\0&t+t^2&0\\0&t&-t^2\end{pmatrix},
\qquad D=\operatorname{diag}(-u,1,-t).
\]
The determinant of $F$ is nonzero. Let $J$ be the negative unit
turn, $Q$ the positive square turn, and $H$ the first matrix.
The identities are $HF=FD$, $tJ^2F=FB$, and
$-(1+t)t^3QJF=FC$, where $B$ and $C$ are the matrices
*repeatPair* and *initial* in the module.

For a positive turn of magnitude $n$ followed in written matrix
order by $2k+1$ negative units, multiply its raw Laurent matrix
by $-(1+t)t^{k+3}$. Its action on $F$ intertwines the exact
matrix $D^{n-2} C B^k$ for $n\ge2$, and $D^{-1} C B^k$ for
$n=1$. Lean checks these identities for arbitrary $n$ and $k$.
The coefficient tracking that supplies regular matrices for
specific endpoint families remains a separate argument.

## Verification

~~~sh
lake build +Proofs.LaurentLeadingProducts +Proofs.ExteriorOddLaurentFrame
lake env leanchecker Proofs.LaurentLeadingProducts
lake env leanchecker Proofs.ExteriorOddLaurentFrame
~~~
