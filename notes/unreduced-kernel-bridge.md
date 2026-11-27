# Unreduced and reduced Burau kernels

`Burau4.Unreduced.rho_eq_one_iff` compares two group homomorphisms on the same `Burau4.Braid`. The unreduced matrices act on columns, with the local block

\[
U_i\big|_{i,i+1}=\begin{pmatrix}1-t&t\\1&0\end{pmatrix}.
\]

Generator `s1` acts on coordinates 0 and 1 in Lean, `s2` on 1 and 2, and `s3` on 2 and 3. The matrix of a braid product is the product of the matrices in the same written order. The Lean proof checks the two braid relations and the distant commutation relation for these matrices.

## Connection with the cyclic cover

Bharathram–Birman–Brendle define the unreduced representation using the action on relative homology of the cyclic cover, with the lifts of the boundary basepoint as the relative subspace. In the column convention, choose meridians for which the Artin generator sends $x_i$ to $x_i x_{i+1} x_i^{-1}$ and $x_{i+1}$ to $x_i$. If $c(w)$ is the relative chain for the lift of $w$ from the chosen basepoint, then $c(uv)=c(u)+t^{\operatorname{exp}(u)}c(v)$ and $c(x_i^{-1})=-t^{-1}c(x_i)$. The two meridian images therefore give columns $(1-t,t)^\mathsf{T}$ and $(1,0)^\mathsf{T}$. This gives the lifted-meridian block `[[1 − t, 1], [t, 0]]`. Rescaling by the diagonal matrix $D=\operatorname{diag}(1,t,t^2,t^3)$ changes that block to $U_i$ via $D^{-1}(-)D$. The preprint writes braid images of arcs on the right. The Lean theorem uses column matrices and compares identities in its specified Artin convention. [Bharathram–Birman–Brendle, version 2, §2](https://arxiv.org/html/2607.05283v2#S2)

## Integral kernel comparison

The row $\ell=(1,t,t^2,t^3)$ and the column $u=(1,1,1,1)^\mathsf{T}$ are fixed by the unreduced generators. The proof uses the first three columns of $P$ for $\ker\ell$ and its last column for the fixed line, with

\[
P=\begin{pmatrix}
-t^3&0&0&1\\
t^2&-t^2&0&1\\
0&t&-t&1\\
0&0&1&1
\end{pmatrix}.
\]

Using 1-based coordinates, the first three columns are $t^{3-j}(e_{j+1}-te_j)$ for $j=1,2,3$. They share a factor of $t^2$ relative to the basis in the task proposal. This common rescaling makes all displayed entries ordinary polynomials. With $R_i$ the challenge reduced generators, the checked equation is $U_iP=P\operatorname{diag}(R_i,1)$ over the integral Laurent ring. The checked determinant is $-t^3(1+t+t^2+t^3)$, which evaluates to $-4$ at $t=1$. Thus $P$ is invertible over the fraction field. The generator equations give the conjugacy on the entire presented group. The coefficient map to the fraction field is injective, so the equivalence of identity matrices descends to the original Laurent ring.

The conjugating determinant vanishes at $t=-1$. Direct integer matrix multiplication shows that $(\sigma_1\sigma_2\sigma_3)^4$ specializes to $I_3$ in the reduced convention and to $I_4+2u(1,-1,1,-1)$ in the unreduced convention. This distinction matters for the Proposition 6.7 audit, which uses the unreduced specialization.

The cyclic-cover chain calculation records the paper convention, and the full-twist specialization is an exact computation. The conjugacy and integral kernel equivalence are checked in Lean.
