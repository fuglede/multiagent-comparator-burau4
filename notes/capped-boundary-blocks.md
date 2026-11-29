# Alternating blocks of capped boundary pushes

Write \(x,y,z\) for the three free capped pushes and put \(p=xy\).
The substitution \(y=x^{-1}p\) gives the free basis \(p,x,z\).
The group is the free product of \(A=\langle p,x\rangle\) and
\(B=\langle p,z\rangle\) amalgamated along \(\langle p\rangle\).

## An integral matrix frame

Use the columns \(e_3,(1,1+t,t)^{\mathsf T},e_1\) in the original
Artin frame. Put \(q=1-t\), \(h=t^2-t+1\), and \(j=t^2+1\).
The three unscaled push matrices become
\[
  X=\begin{pmatrix}t^3&0&0\\0&th&tq\\0&jq&h\end{pmatrix},\qquad
  Y=\begin{pmatrix}t^3&0&0\\0&th&-q\\0&-tjq&h\end{pmatrix},\qquad
  Z=\begin{pmatrix}h&-jq&0\\-tq&th&0\\0&0&t^3\end{pmatrix}.
\]
These preserve the Hermitian form \(\operatorname{diag}(1,s,1)\),
where \(s=t+t^{-1}\). Their product \(P=XY\) is diagonal with
entries \(t^6,t^4,t^2\). Thus an \(A\)-matrix separates the first
coordinate and a \(B\)-matrix separates the third coordinate.
The frame has determinant \(-(1+t)\), so its nonzero determinant
permits cancellation by its adjugate over the integral Laurent ring.
[Checked frame and matrix lemmas](../Proofs/CappedBoundaryBlocks.lean)

## Normal form under two deletions

The homomorphism sending \(x,z\) to one and preserving \(p\) has
free kernel on \(x_n=p^n x p^{-n}\) and \(z_n=p^n z p^{-n}\),
for \(n\in\mathbb Z\), by the Schreier transversal \(p^n\).
If a word is killed by the deletions of \(x\) and \(z\), its total
\(p\)-exponent is zero. Conjugate and reduce it in this free kernel.
Grouping successive generators of each type then gives a cyclically
alternating product \(A_1 B_1\cdots A_m B_m\) of nontrivial blocks.
The blocks have zero \(p\)-exponent and hence lie outside the common
cyclic subgroup. The deletion of \(z\) preserves the \(x_n\).
The deletion of \(x\) sends \(p\) to \(y\), so the \(z_n\) map to
the free Schreier basis \(y^nzy^{-n}\). Consequently both ordered
products \(A_1\cdots A_m\) and \(B_1\cdots B_m\) are one.

Every block outside \(\langle p\rangle\) has both off-diagonal
entries in its active two-plane nonzero. In the left group, the
two fixed row slopes of \(P\) in the \(J,K\) model are \(1\) and
\(-t^{-1}\). The first has the backward period \(K,J\), with
successive slopes \(1,t^{-4}\). The second has the backward
period \(J^{-1},K^{-1}\), with slopes \(-t^{-1},-t^{-3}\).
The two-color ping-pong domains are disjoint. A reduced word
fixing either slope must be a power of \(JK\), by peeling its
periodic code. A vanishing off-diagonal would fix one of these
row lines. In the right group use the coordinate swap of the
first and third variables with sign change on the middle
variable. It sends \(X\) to \(Z\) and \(P\) to \(t^8P^{-1}\),
which gives the same projective stabilizers. [Two-color domains](capped-boundary-push.md)

## Two, four, and six alternating blocks

The two deletion identities immediately exclude a single block
pair. At two pairs an identity would make \(A_1\) commute with
\(B_1\). The \((1,3)\)-entry of \(A_1 B_1\) is zero and the
corresponding entry of \(B_1 A_1\) is a product of nonzero
off-diagonals.

At three pairs an identity, with the two deletion products, gives
\[
 A_1 B_1 A_2 B_2 = B_1 B_2 A_1 A_2.
\]
Compare the \((3,3)\)-entry and cancel the common terms. This
leaves
\[
 (A_1)_{32}(A_2)_{23}(B_2)_{33}
 \bigl((B_1)_{22}-(B_1)_{33}\bigr)=0.
\]
The two off-diagonals are nonzero and \((B_2)_{33}\) has
Laurent norm one. Thus \((B_1)_{22}=(B_1)_{33}\). The third
column norm of \(B_1\) is one. The second column norm is \(s\),
so equality of the diagonal entries forces the norm of
\((B_1)_{12}\) to vanish. This contradicts its nonzero value.

Every nontrivial element selected by the two deletions and lying
in the integral matrix kernel therefore needs at least eight
alternating blocks in this splitting. The matrix frame,
isometry, block preservation, and entry obstructions are checked
in Lean. The Schreier normal form and the ping-pong stabilizer
steps above give the paper deduction of the block bound.

~~~sh
lake build +Proofs.CappedBoundaryBlocks
ulimit -s unlimited
lake env leanchecker Proofs.CappedBoundaryBlocks
~~~
