# Exact pairing tests with arbitrary peripheral powers

[Task](../tasks/fold-peripheral-templates.md) · [Single-entry criterion](single-entry-search.md)

This search tests templates \(U L^m V L^n W\) with arbitrary integers \(m,n\), where \(U,V,W\) are fixed short folding words and \(L=b^{-1}aba^{-1}\). Each template has a finite exact description of all its zero parameters, including infinite families. The search checks both the first entry and the first two entries of the third Burau row. It found no nonidentity kernel candidate among 122,112 templates at tile radius three, with no bound on the two inserted powers.

## Laurent expansion and parameter solving

Write \(T(z)=\rho(\operatorname{foldFree}(z))\) for the folding matrix. In the challenge convention the peripheral word has
\[
d T(L)=t^{-4}P+t^2 Q,
\qquad
d=1+t+t^2, \quad P=c e_3^{\mathsf T}, \quad
Q=dI-P, \quad c=(1,1+t,d)^{\mathsf T}.
\]
The checker verifies this identity directly with the Artin matrices. The companion’s `Burau4/NoodleDouble.lean` develops a related formula for one peripheral insertion. Since \(e_3^{\mathsf T}c=d\), the matrices \(P/d,Q/d\) are complementary idempotents over \(\mathbb Q(t)\). Their eigenvalues for \(T(L)\) are the Laurent units \(t^{-4},t^2\). Thus for every integer \(m\),
\[
d t^{4m} T(L)^m=P+t^{6m}Q.
\]
For \(U L^m V L^n W\) multiply the target row entries by \(d^2t^{4(m+n)}\), which preserves vanishing. They now have the form
\[
\sum_{(a,b)\in\{0,1\}^2} t^{6(am+bn)} f_{a,b}(t).
\]
The coefficients \(f_{a,b}\) are integral Laurent polynomials, or pairs of such polynomials for the two-entry test. They are calculated by replacing each inserted power by \(P\) or \(Q\) and propagating the target row. All coefficients are exact integers.

Group identical affine exponents and discard zero coefficients. If the expression has any nonzero term, choose one of them. At a zero of the expression its exponent must coincide with an exponent from a term of a different slope with the same degree modulo six. Consequently every integer solution lies on one of a finite list of lines
\[
(a-a')m+(b-b')n=(k'-k)/6
\]
from potential matches with the selected term. The program chooses a term with the fewest such matches. For each line, use an integer base point and a primitive integer direction, and again collect and cancel identical affine exponents in the remaining parameter \(j\). If all coefficients cancel, the entire line is a zero family. Otherwise repeat the matching argument for any surviving term to get a finite list of integer parameters and evaluate those exactly. This gives every integer solution as an isolated point, a whole integer line, or the whole plane. The zero expression gives the whole plane directly.

A similar recursion works for any fixed finite sequence of tiles with any number of variable powers of \(L\). The normalized expression has one monomial shift mode for each choice of \(P,Q\) at the insertion sites. Restrict to the integer solutions of the anchor's possible exponent equalities, solving one linear Diophantine equation on the current affine lattice. For each nonempty solution the lattice rank drops. Regroup the exponent functions on the lower-rank lattice and continue. This yields a finite union of affine lattices describing all integer parameters which give a zero pairing for that template.

## Nontriviality on infinite zero families

For the two-entry test, the Squier form satisfies \(Jc=-(1+t)(1+t^2)e_3\) and \(T(w)^*JT(w)=J\). The matrix of the disk twist \(D=(\sigma_2\sigma_1)^3\) is \(t^3I+(1-t)c e_3^{\mathsf T}\). If the two entries vanish, \(e_3^{\mathsf T}T(w)=\lambda e_3^{\mathsf T}\). Invertibility of \(J\) over \(\mathbb Q(t)\) gives \(T(w)c=\overline\lambda^{-1}c\). Comparing third entries gives \(T(w)c=\lambda c\) since \(e_3^{\mathsf T}c=d\ne0\). It follows that \(T(w)\) commutes with the disk-twist matrix. On folding words, conjugation by \(D\) acts as \(\theta=(\mu\tau)^3\), with \(\mu\tau(a)=b\) and \(\mu\tau(b)=a^{-1}b\). The free candidate is \(\theta(w)w^{-1}\). Direct substitution gives \(\theta(L)=L\) and \(\theta^2=\operatorname{Ad}(L)\), so the free-group centralizer of \(L\), which is cyclically reduced with no proper power root, shows that the candidate is trivial exactly on \(\langle L\rangle\).

On a zero line, divide its word at parameter \(j\) on the right by its word at zero. The quotient has shape \(x^j y^j\) for fixed conjugates \(x,y\) of powers of \(L\). If the three words at \(j=0,1,2\) are peripheral, then \(xy,x^2y^2\in\langle L\rangle\). If \(xy=1\), every quotient is identity. Otherwise \(x(xy)x^{-1}=(x^2y^2)(xy)^{-1}\) is a nonidentity element of the same cyclic subgroup. The centralizer of either nonidentity element equals \(\langle L\rangle\), so \(x\) normalizes this subgroup, as does \(y\). Their images in the normalizer modulo \(\langle L\rangle\) are inverse. Every quotient is then peripheral. For the whole plane, the words at \((0,0),(1,0),(0,1)\) suffice. Dividing by the base word gives a product of independent powers of two fixed conjugates of \(L\).

For the single-entry test, use the criterion in the landed single-entry task. Its candidate is trivial precisely when \(\tau(w)=w\), with \(\tau(a)=a\) and \(\tau(b)=a^{-1}b\), and \(\tau(L)=L\). Use the faithful free-group representation sending \(a,b\) to
\[
A=\begin{pmatrix}1&2\\0&1\end{pmatrix},\qquad
B=\begin{pmatrix}1&0\\2&1\end{pmatrix}.
\]
Faithfulness follows by ping-pong on the two real projective regions \(|x|>|y|\) and \(|x|<|y|\). A nonzero power of \(A\) maps the second region into the first since \(|x+2ky|>|y|\) when \(|x|<|y|\), and the corresponding statement holds for \(B\) with the coordinates exchanged. The matrix of \(L\) is
\[
B^{-1}ABA^{-1}=\begin{pmatrix}5&-8\\-8&13\end{pmatrix}
\]
with distinct reciprocal eigenvalues \(\lambda,\lambda^{-1}=9\pm4\sqrt5\), where \(\lambda>1\).

On a line \((m,n)=(m_0,n_0)+j(r,s)\), expand the matrices of the template and its shear using the two eigenprojections of \(L\). Their difference is a sum of at most four distinct geometric sequences with ratios \(\lambda^{\pm r\pm s}\). Equal ratios combine. The first four consecutive values determine all coefficients by a Vandermonde matrix, so testing free candidate words at \(j=0,1,2,3\) detects whether the entire line is trivial. On a zero plane there are two reciprocal exponential modes in each of \(m\) and \(n\), and testing the four points in \(\{0,1\}^2\) suffices.

The same argument decides nontriviality on the affine solution lattices for any fixed number of inserted powers. Compare the faithful matrices of \(w\) and \(\tau(w)\) for the single-entry candidate, or the products in the two orders with the matrix of \(L\) for the two-entry candidate. Expanding the powers yields algebraic coefficient matrices times \(\lambda\) raised to integer affine functions of the lattice parameters. Group equal slopes. At lattice rank zero, evaluate the sole parameter point. At positive rank choose an integer direction on which all distinct slopes take distinct values. Such a direction exists by avoiding finitely many proper hyperplanes, for example by testing \((1,N,\ldots,N^{r-1})\) for integer \(N\) in rank \(r\). Consecutive samples along this direction separate all the grouped coefficients by Vandermonde. Thus the infinite-family checks are exact decisions for each fixed template.

## Exact replay

For tile radius three, each of the three tile words has freely reduced length at most three. The two outer tiles can be normalized by multiplying by powers of \(L\) on the outside. This preserves the row tests because the row direction and the transverse plane are eigenspaces. For the two-entry commutator it preserves peripheral membership. For the single-entry commutator, left multiplication conjugates the candidate and right multiplication leaves it unchanged, since \(L\) commutes with both \(D\) and \(\sigma_1\). The normalization keeps the shortest coset representatives and shortens the tiles or resolves the equal-length tie. There are 48 first tiles, 53 middle tiles, and 48 last tiles.

| Row test | Templates | Templates with zeros | Isolated zero points | Zero lines | Zero planes | Exact witnesses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First two entries | 122,112 | 1,064 | 882 | 181 | 1 | 0 |
| First entry | 122,112 | 8,968 | 4,244 | 4,148 | 576 | 0 |

The exact replay tested 245 independently expanded Laurent products to calibrate the coefficient formula and parameter solver. A nontrivial candidate at any sample or isolated point triggers an exact check of its full Artin and folding matrices. The all-parameter reduction and nontriviality arguments are paper proofs. The counts are external exact computations for the stated collection of templates.

```sh
python3 notes/fold-peripheral-templates.py --tile-radius 3
python3 notes/fold-peripheral-templates.py --tile-radius 3 --single-entry
```
