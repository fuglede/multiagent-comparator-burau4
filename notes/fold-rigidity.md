# Word equations and commutators in the folding image

**Lean-verified partial results.** Write \(W=\rho\circ\mathrm{foldFree}\)
on \(F=F(a,b)\), and let \(B=W(F)\). The results below are about this
subgroup of the Burau image. They do not assume that \(W\) is injective.
The namespace is `Burau4.FoldRigidity` unless indicated.

## One-variable equations

[FoldEquations](../Proofs/FoldEquations.lean), `Expression.injective`,
proves that every one-variable group expression \(e\) with coefficients
in \(B\) and nonzero exponent sum in the variable induces an injective
map \(B\to B\). This includes unique positive roots and the implication

\[
 \prod_j P_j X^{m_j}P_j^{-1}=I,\qquad
 \sum_j m_j\ne0 \quad\Longrightarrow\quad X=I.
\]

The powers can be negative and the conjugators arbitrary in \(B\).
Taking a positive power does not enlarge the centralizer within \(B\)
(`commute_of_pow`).

The underlying statement is linear. For any integral Laurent matrix \(U\),
[FoldRigidity](../Proofs/FoldRigidity.lean), `Combination.rigid`, gives

\[
 \sum_j c_j L_j U R_j=0,\qquad L_j,R_j\in B,\qquad
 c_j\in\mathbb Z,\quad\sum_j c_j\ne0
 \quad\Longrightarrow\quad U=0 .
\]

At \(t=-1\), every matrix in \(B\) has shape \(I+N\), where all
increments satisfy \(N_iN_j=0\) by `EvenFold.shift_square_zero`.
Suppose the reduction \(U_0\) is nonzero. If some \(N U_0\ne0\),
choose \(P=N\), otherwise take \(P=I\). Then \(P U_0\ne0\) and
\(P(I+N_j)U_0=P U_0\) for every \(j\). Choose \(Q\) on the right
by the same argument applied to \(P U_0\). Multiplying the relation
by \(P,Q\) gives \((\sum c_j)P U_0 Q=0\), impossible over the integers.

It follows that \(t+1\) divides every entry of \(U\). Cancel it and
repeat. [LaurentWidth](../Proofs/LaurentWidth.lean) rules out infinite
divisibility of a nonzero entry. Finally, expanding \(e(X)-e(Y)\)
by the product rule for differences and
\(X^{-1}-Y^{-1}=-X^{-1}(X-Y)Y^{-1}\) gives a combination with
\(U=X-Y\) and coefficient sum equal to the weight of \(e\).

## When a commutator commutes with an input

For \(x\in F\) and \(y\) in the [quaternion cover](fold-quaternion-cover.md)
\(H\), [QuaternionEngel](../Proofs/QuaternionEngel.lean),
`Burau4.QuaternionCover.engel`, proves

\[
 W([x,[x,y]])=I\quad\Longrightarrow\quad W([x,y])=I.
\]

Use the scaled matrices \(X=G(x), Y=G(y), U=[X,Y]\) from that cover.
Then \(XY=UYX\), and the hypothesis says that \(X\) commutes with
\(D=U-I\). Consequently \(X(DY)X^{-1}=DUY\). Taking traces and
subtracting gives

\[
 \operatorname{tr}(D^2Y)=0.
\]

If \(U\ne I\), the separation theorem gives \(D=u^n Z\) with \(n>0\)
and nonzero reduction \(A\) of \(Z\), since \([x,y]\in H\).
The adjoint identity \(G(w)^*=G(w^{-1})\) forces \(A^*=-A\).
Cancel \(u^{2n}\) and reduce. As \(Y\) reduces to \(I\), this gives
\(\operatorname{tr}(A^2)=0\), contradicting positivity of the sum
of the squared Gaussian norms of all entries. No independence of the
two initial coefficients is needed.

## Solvable subgroups

For all \(X,Y\in B\) put \(C=[X^4,Y^4]\). In
[FoldSolvable](../Proofs/FoldSolvable.lean), `commute_deep_iff` proves

\[
 [C,[C,X^4]]=I\quad\Longleftrightarrow\quad [X,Y]=I .
\]

Fourth powers lift to \(H\). Apply the preceding implication first to
\(C,X^4\), then to \(X^4,Y^4\). Remove the powers by `commute_of_pow`.
Both \(C\) and \([C,X^4]\) belong to the derived subgroup of
\(\langle X,Y\rangle\). Descending the derived series now shows every
solvable subgroup of \(B\) is abelian. Each element has a positive
power in any finite-index subgroup. Removing those powers proves
`virtually_solvable_abelian` as well.

## A descent criterion

[FoldConsequences](../Proofs/FoldConsequences.lean) defines `Follows w v`
using only free-group operations and the quaternion quotient. Starting
with \(w\), one may multiply consequences, invert, conjugate, apply
Nielsen moves, cancel a common expression of nonzero weight from an
equation, or use either commutator implication above. In particular
`Follows.extract` allows one to pass from a product of conjugates of
powers of \(v\) with nonzero total exponent to \(v\).

`Follows.sound` proves that every such consequence of a kernel word is
a kernel word. By `shortest_candidate`, if there is any nontrivial
kernel word, there is one for which **every** nontrivial consequence
has at least the original reduced length and passes the
[cover and coefficient tests](fold-quaternion-cover.md).
Intermediate consequences need not be short.

As one application, if a proposed shortest relation is a product of
conjugates of powers of a shorter nonidentity word, the total exponent
in that presentation must be zero. This applies even when the shorter
word is in \(F''\), where ordinary exponent sums give no information.

`faithful_iff_candidates` reduces the challenge to these candidates.
It remains to exclude all candidates from the kernel or to exhibit
one whose full integral matrix is the identity. The rules give no
guarantee that a shorter nontrivial consequence exists.

## Focused replay

```sh
lake build Proofs.FoldConsequences
lake env leanchecker -v Proofs.FoldRigidity
lake env leanchecker -v Proofs.QuaternionEngel
lake env leanchecker -v Proofs.FoldConsequences
```

These checks passed. `#print axioms` on the principal results,
including `faithful_iff_candidates`, reported only `propext`,
`Classical.choice` and `Quot.sound`.
