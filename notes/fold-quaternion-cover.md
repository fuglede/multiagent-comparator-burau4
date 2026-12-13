# The quaternion cover and the expansion at \(t=i\)

**Lean-verified partial results.** Let \(F=F(a,b)\) be the free folding
group, \(W=\rho\circ\mathrm{foldFree}\), and \(H\) the kernel of
\(F\to Q_8\) sending \(a,b\) to the two standard quaternion generators.
The Lean namespace is `Burau4.QuaternionCover`. The central result of
[QuaternionKernel](../Proofs/QuaternionKernel.lean) is

\[
 \ker W\ \subseteq\
 \ker W_{-1}\cap\ker W_{1+\epsilon}\cap\ker X_i=[H,H].
\]

Here \(\epsilon^2=0\) and \(X\) is the
[normalized folding representation](../Proofs/NormalizedReflectionFrame.lean).
The first two specializations are in the original frame. Taking the third
in the normalized frame matters at this degenerate parameter.
`three_specializations` proves the equality and
`mem_commutator_of_rho_eq_one` proves the inclusion.

[QuaternionCriterion](../Proofs/QuaternionCriterion.lean) combines the
result with the [mod-three cover](fold-three-cover.md) and
[occurrence bounds](fold-turn-mass.md). For any nonidentity kernel braid,
`kernel_braid` produces its unique folding word. After every sequence of
Nielsen moves the result belongs to both cover commutators, has at least
fourteen occurrences of each generator, and satisfies the higher
coefficient tests below. `faithful_iff_refined` is a reduction. Whether
any such nonidentity word is killed by \(W\) remains open.

## Nine coordinates

Write \(E\) for the [parity cover](fold-even-jet.md). In order, let

\[
 e_0=a^2,\quad e_1=[b,a],\quad e_2=b^2,\quad
 e_3=abab^{-1},\quad e_4=ab^2a^{-1}.
\]

The image of \(E\) in \(Q_8\) is central, and \(H\subseteq E\).
With \(r=e_0\), [QuaternionCover](../Proofs/QuaternionCover.lean)
checks a Schreier rewriting with representatives
\(1,a,r,ra,b,rab,rb,ab\). It generates \(H\) by \(r^2\) and the pairs
\(e_j r^{-1}, r e_j\) for \(j=1,2,4\), together with
\(e_3,r e_3 r^{-1}\).

At \(i\) the normalized generators become

\[
 X_i(a)=\operatorname{diag}(i,-i,1),\qquad
 X_i(b)=\begin{pmatrix}0&-1&0\\1&0&0\\0&1-i&1\end{pmatrix}.
\]

On \(H\), \(X_i\) is a translation with last row \((p,q,1)\) and
identity first two rows. The homomorphism `vector` remembers \((p,q)\)
in \(\mathbb Z[i]^2\). The first generator has zero vector. For
\(j=1,2,3,4\) the first member of each pair has the following vector,
and the second has the negative.

\[
 (2i,0),\quad(-1+i,-1+i),\quad(2,0),\quad(1+i,-1-i).
\]

Zero translation forces the two signed multiplicities in each pair to
agree. The five parity coordinates then force those multiplicities and
the exponent of \(r^2\) to vanish. This proves `joint_ker` on \(H\)
and `joint_kernel` on \(F\). The latter uses \([E,E]\subseteq H\).
See [QuaternionTranslation](../Proofs/QuaternionTranslation.lean) and
[QuaternionCoordinates](../Proofs/QuaternionCoordinates.lean).

### Why an abelian quotient cannot replace this test

Put \(c=[b,a]\), \(d_0=caca^{-1}\), \(d_{n+1}=[d_n,c]\).
[QuaternionDepth](../Proofs/QuaternionDepth.lean) proves

\[
 d_n\in\gamma_{n+1}(F'),\qquad
 \operatorname{vector}(d_n)=(2^n(-2+2i),0).
\]

For every homomorphism \(f\) from \(F\) to an abelian group,
\(d_{n+1}\) lies in \([\ker f,\ker f]\), since \(F'\subseteq\ker f\).
Nevertheless `outside` and `nested_ne_one` show that every \(d_n\)
escapes \([H,H]\) and has nonidentity Burau matrix.

## Higher orders

Set \(s=t+t^{-1}\). Adjoin \(u\) with \(u^2=s\) to the integral
Laurent ring. Reduction at \(u=0,t=i\) takes values in the Gaussian
integers. [QuaternionLocal](../Proofs/QuaternionLocal.lean) proves that
a Laurent polynomial vanishing at \(i\) is divisible by \(s\) and that
multiplication by \(u\) is injective. For \(D=\operatorname{diag}(1,1,u)\),
[QuaternionGauge](../Proofs/QuaternionGauge.lean) constructs \(G\) with

\[
 G(w)D=D X(w),\qquad G(w)^*=G(w^{-1}).
\]

The involution inverts \(t\) and fixes \(u\). Preservation of the form
\(D^2\) gives the needed factor \(s\) in the upper right entries of \(X\).
The construction uses no inverse of \(u\).

`Term w n A` means \(G(w)=1+u^n Z\) with \(Z\) reducing to \(A\).
It permits \(A=0\). For \(w\in H\), the order-one coefficient is

\[
 L(p,q)=\begin{pmatrix}
 0&0&-\bar p\\0&0&-\bar q\\p&q&0
 \end{pmatrix}.
\]

At a common positive order coefficients add under multiplication.
A commutator of orders \(m,n>0\) has coefficient \(AB-BA\) at
\(m+n\). [QuaternionBracket](../Proofs/QuaternionBracket.lean) and
[QuaternionGraded](../Proofs/QuaternionGraded.lean) thus give additive
maps `initial n` on \(\gamma_{n+1}(H)\) at order \(n+1\), vanishing
both on the next lower central term and on Burau kernel words.

[LaurentWidth](../Proofs/LaurentWidth.lean) bounds divisibility by the
width of a Laurent polynomial. Each factor of \(s\) consumes two units
of width. Applying the bound to the two components of a ramified
coefficient proves `all_orders` in
[QuaternionSeparation](../Proofs/QuaternionSeparation.lean).
Vanishing to every order is equivalent to \(W(w)=1\). This establishes
separation of the **matrix image**. Showing every nontrivial free word
has a nonzero coefficient would settle faithfulness.

## A signed-area test

For two vectors, take the four coordinates \((\Re p,\Im p,\Re q,\Im q)\).
Write \(p_{ij}\) for the two-row minors, indexed from zero.
Four entries of the bracket of their \(L\) matrices give

\[
 (-2p_{01},-2p_{23},-p_{02}-p_{13},p_{12}-p_{03}).
\]

[QuaternionArea](../Proofs/QuaternionArea.lean) proves that the sum of
these vectors for any product of commutators in \(H\) is independent
of the factorization (`total_eq`) and vanishes on the kernel
(`total_zero`). For **one** commutator, the Plücker relation then
gives \(p_{02}^2+p_{03}^2=0\), so all six minors vanish. For a product,
different terms can cancel.

For skew-Hermitian \(A,B\), a nonzero bracket \(C=AB-BA\) cannot
commute with \(B\). Otherwise cyclicity would give
\(\operatorname{tr}(C^2)=0\), contradicting positivity of
\(\operatorname{tr}(C^*C)\). Thus a pair with a nonzero minor keeps
a nonzero leading bracket through any finite sequence of replacements
\(x\gets[x,y]\) or \(y\gets[y,x]\). See
[QuaternionSkew](../Proofs/QuaternionSkew.lean) and
[QuaternionPairs](../Proofs/QuaternionPairs.lean).

Conjugating by \(a\) rotates \((p,q)\) to \((-ip,iq)\). For any
nonzero vector, the two vectors have a nonzero minor. This supplies
examples in every derived term (`unbounded`). More precisely,
[QuaternionOrbit](../Proofs/QuaternionOrbit.lean), `sharp m n`,
starts with \(d_{m+1}\) and its rotation and detects a word

\[
 w\in\gamma_{m+2}(F')\cap
 \bigl(\gamma_{n+1}(H)\setminus\gamma_{n+2}(H)\bigr),
 \qquad \mathrm{initial}_n(w)\ne0,\quad W(w)\ne1 .
\]

Both depths are arbitrary. [Word equations and commutators](fold-rigidity.md)
extends the commutator argument to pairs whose first coefficients commute.

## Focused replay

```sh
lake build Proofs.QuaternionOrbit Proofs.QuaternionCriterion
lake env leanchecker -v Proofs.QuaternionOrbit
```

The build and individual replay passed. The main declarations, including
`sharp` and `faithful_iff_refined`, use only `propext`, `Classical.choice`
and `Quot.sound` according to `#print axioms`.
