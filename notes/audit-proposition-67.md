# Obstruction to the unequal-intersection step

This audit concerns Proposition 6.7, Corollary 6.8, and Theorem 6.9 of version 2 of Bharathram–Birman–Brendle. Proposition 6.7 is Proposition 6.4 in version 1. For a four-strand braid in the kernel of the unreduced Burau specialization at \(t=-1\), any fifth-strand push that gives parity for both test arcs gives equal geometric intersection counts. An explicit nonidentity Brunnian braid lies in this specialized kernel. Consequently the conclusion of Proposition 6.7 and the assertion in the proof of Theorem 6.9 that every nonidentity Brunnian braid has a conjugate satisfying its proper-product hypothesis are incompatible. A geometric certificate is still needed to determine whether this witness or a conjugate satisfies that hypothesis. [Preprint v2, §§2–6](https://arxiv.org/html/2607.05283v2#S6) · [Preprint v1, §6.3](https://arxiv.org/html/2607.05283v1#S6.SS3)

## An explicit Brunnian witness

In the Artin presentation use products with the column-vector Burau convention of `Statement.lean`. Write \([u,v]=uvu^{-1}v^{-1}\) and set

\[
\begin{aligned}
x&=A_{14}=\sigma_3\sigma_2\sigma_1^2\sigma_2^{-1}\sigma_3^{-1}, &
y&=A_{24}=\sigma_3\sigma_2^2\sigma_3^{-1}, &
z&=A_{34}=\sigma_3^2,\\
C&=(\sigma_1\sigma_2)^6, &
U&=[x,[y,z]], &
\Phi&=[C,U].
\end{aligned}
\]

The standard pure braid \(A_{i4}\) becomes the identity on deleting either strand \(i\) or strand 4. Thus each of the four deletion maps on pure braids kills \(U\), and hence kills \(\Phi\). The replay below also performs each deletion on persistent strand labels and verifies free reduction to the empty word.

The unreduced matrix \(B_i(t)\) for \(\sigma_i\) has the block \(\left(\begin{smallmatrix}1-t&1\\t&0\end{smallmatrix}\right)\) in rows and columns \(i,i+1\). For four strands,

\[
\bigl(B_1(-1)B_2(-1)\bigr)^3=
\begin{pmatrix}
 1&2&2&0\\ -2&-3&-2&0\\ 2&2&1&0\\0&0&0&1
\end{pmatrix}.
\]

This matrix squares to the identity. Therefore \(C\), and hence \(\Phi\), has identity image at \(-1\). Each generator in the standard embedding into \(B_5\) has the four-strand matrix as its upper-left block and acts as the identity on the fifth coordinate. This proves the same assertion for the embedded braid. A change of coordinates for the standard embedded disk conjugates the image and preserves identity. The displayed columns act on the left and compose in ordinary function-composition order. The corresponding right action uses the inverse of each left-action map and therefore the inverse matrix. In the preprint’s geometric convention, the written right-action word for a product of fixed physical maps reads those maps in reverse order. The same specialized-kernel property holds in either convention. In particular the reversal of \(C\) has image the identity too, since \((\sigma_2\sigma_1)^6\) is conjugate to \((\sigma_1\sigma_2)^6\).

At \(t=2\), the first two entries of the first row of the four-strand matrix for \(\Phi\) are \(2645/512\) and \(-207/128\). The first coordinate of the image of \(e_1-e_2\) is therefore \(3473/512\), which differs from 1. This gives an exact certificate of nontriviality and also detects \(\Phi\) on the reduced module, the sum-zero submodule of the unreduced column module. Evaluation at 2 is an evaluation of the Laurent ring in \(\mathbb Q\).

There is also a group-theoretic certificate. Set \(d=xyz\), the fourth-strand push around the other three points in the standard pure generators. The full twists satisfy \(\Delta_4^2=\Delta_3^2d\), where \(\Delta_4^2\) is central and \(\Delta_3^2=(\sigma_1\sigma_2)^3\). Thus \(C\) acts on the fourth-strand pushing group \(K_4=F(x,y,z)\) by conjugation by \(d^{-2}\). The free reduction of \(U\) in this basis is nonempty and its abelianization is zero. The centralizer of \(d^2\) is cyclic, and any generator of this centralizer has nonzero abelianization because \(d^2\) does. No nonidentity element of that cyclic group can have zero abelianization, so \(U\) and \(d^2\) do not commute.

## All fifth-strand pushes at the specialization

Use the disk and endpoints of Figure 2.2, so \(\alpha\) runs from \(p_1\) to \(p_2\) and the reference arc \(b=\beta_*^3\) runs from the boundary basepoint \(p_*\) to \(p_3\). A push in \(K_5\) fixes \(p_3\) and the boundary, and the embedded pure \(\Phi\) also fixes these endpoints. Use the preprint's right action on arcs and write \(b_1=b\cdot f(\Phi)\cdot\Gamma\) and \(b_0=b\cdot\Gamma\). Denote by \(m_{b_j}\) a based oriented meridian obtained by following a parallel of \(b_j\), encircling \(p_3\) once, and returning along the other side. [Preprint v2, §2 and Figure 2.2](https://arxiv.org/html/2607.05283v2#S2)

Let \(\mathbb Z_-\) be the sign local system, whose monodromy on each puncture meridian is \(-1\). Retraction of the punctured disk onto an oriented meridian rose relative to its vertex identifies \(H_1(D_5,\{p_*\};\mathbb Z_-)\) with the specialization at \(t=-1\) of the relative homology module of the infinite cyclic cover. Indeed, the relative chains of the lifted rose consist of a free Laurent module in degree one and zero in degree zero. Specializing the deck action to multiplication by \(-1\) gives the relative sign chains. This is the geometric unreduced Burau module. Equivalently, the displayed matrices are the abelianized Fox Jacobians of the meridian action \(m_i\mapsto m_i m_{i+1}m_i^{-1},\ m_{i+1}\mapsto m_i\) on generators. With the meridians as columns, derivatives give \(1-t,t\) in the first column of the block and \(1,0\) in its second column. [Preprint v2, §2](https://arxiv.org/html/2607.05283v2#S2)

Fix the initial sheet at \(p_*\) and a sign trivialization along \(\alpha\). Twisted algebraic crossing with the proper arc \(\alpha\) defines an integer-valued functional on \(H_1(D_5,\{p_*\};\mathbb Z_-)\). Equivalently, one pairs with the locally finite dual-sign chain given by \(\alpha\). The ends of \(\alpha\) are at deleted punctures, and \(\alpha\) avoids the relative basepoint, so crossing with it vanishes on relative boundaries. At a crossing of \(b_j\) with \(\alpha\), the weight of the outgoing segment is the ordinary crossing sign multiplied by the sign transport between the chosen sheets. This is \(\epsilon_i(-1)^{k_i}\) in Moody's notation. On the parallel return segment, the puncture meridian has multiplied the coefficient by \(-1\) and reversal has multiplied the crossing sign by \(-1\). The outgoing and return crossing weights therefore agree. The small endpoint meridian misses \(\alpha\). Thus the functional takes the value \(2\mathbb M(\alpha,b_j)(-1)\) on the class of \(m_{b_j}\), with consistent choices of sheets. Independent choices can change a global sign. [Preprint v2, §2](https://arxiv.org/html/2607.05283v2#S2)

Since \(f(\Phi)\) acts as the identity on the specialized homology, \([m_{b_1}]=[m_{b_0}]\). This holds for every \(\Gamma\) in \(K_5\), including either choice in the construction of Proposition 6.7. Applying the functional, canceling 2 in \(\mathbb Z\), and taking absolute values gives

\[
\bigl|\mathbb M(\alpha,b_1)(-1)\bigr|=\bigl|\mathbb M(\alpha,b_0)(-1)\bigr|.
\]

In minimal position, adjacent crossings contribute terms \(\epsilon_i t^{k_i}\), and \(k_{i+1}-k_i\) is the signed puncture count of the intervening disk. The parity condition says that the two signs are opposite exactly when that count is odd. Thus \(\epsilon_i(-1)^{k_i}=\epsilon_{i+1}(-1)^{k_{i+1}}\). All evaluated terms have a single sign, so the absolute value equals the number of intersections in minimal position, including when that number is zero. If both arcs satisfy parity, it follows that \(\iota(\alpha,b_1)=\iota(\alpha,b_0)\). Specialization and Brunnian membership are both preserved under conjugation. [Preprint v2, Lemmas 3.1 and 4.2](https://arxiv.org/html/2607.05283v2#S4)

## Positive intersection for Brunnian braids

For a nonidentity Brunnian braid, the test arc has positive geometric intersection with \(\alpha\). Suppose instead that a representative \(\beta\) of \(b\cdot\Phi\) is disjoint from \(\alpha\). Since the reference arc \(b\) also misses \(\alpha\), take a small closed regular disk neighborhood \(N\) of \(\alpha\) containing just \(p_1,p_2\) and disjoint from both arcs. After deleting \(p_1\), replacing the punctured disk \(N\setminus\{p_2\}\) by its boundary is a deformation retraction, hence the inclusion of the complement of the interior of \(N\) is a homotopy equivalence relative to the endpoints of the test arcs. The deletion of a Brunnian braid is trivial, so the arcs are homotopic relative to their endpoints in this complement and therefore isotopic as simple arcs in the original four-strand disk by bigon elimination. A pure braid preserving the isotopy class of \(b\) can be represented by a map fixing a neighborhood of \(b\) pointwise. The complement of this neighborhood is a disk with the other three punctures. After forgetting \(p_3\), the inclusion of this disk just adds a collar along its boundary. The inclusion induces an isomorphism of the corresponding mapping class groups relative to the boundary. The braid is supported on the smaller disk and its image under forgetting \(p_3\) is trivial, forcing \(\Phi=1\). In particular the positive-intersection hypothesis in Corollary 6.8 holds for every nonidentity Brunnian conjugate in the audit. [Preprint v2, Figure 2.2 and Corollary 6.8](https://arxiv.org/html/2607.05283v2#S6)

## What remains in the geometric premise

The specific loop \(\Gamma_1\) in Figure 6.3 can be read using downward cut rays from the first three punctures. Label a rightward crossing of ray \(i\) by \(i\) and a leftward crossing by \(-i\). Starting at \(p_4\) in the indicated direction, the crossings are

```text
-3 -2 -3 2 3 -1 -3 -2 3 2 3
```

To trace the word, number the twelve crossings of \(\Gamma_1\) with the full horizontal line through the punctures from left to right, omitting its basepoint. Starting at \(p_4\) on the lower side, the order is \(3,10,7,6,11,2,1,12,5,8,9,4\). The crossings numbered 2 through 6 lie on \(\alpha\), and their signs alternate when ordered along \(\alpha\). The downward rays are crossed only during the lower-half-plane segments.

The cuts give the free basis in which the three counterclockwise nested loops \(y_1,y_2,y_3\) of Figure 6.13 have words \((3)\), \((2,3)\), and \((1,2,3)\). Substitution and free reduction give \(\Gamma_1=y_2^{-1}y_1^{-1}y_2^2y_3^{-1}y_2^{-1}y_1y_2\). [Figure 6.3](https://arxiv.org/html/2607.05283v2/gamma1.png) · [Figure 6.13](https://arxiv.org/pdf/2607.05283v2#page=25)

In this basis any nonidentity word \(w\) has a conjugate with the prescribed suffix \(\Gamma_1\) and no free cancellation at the join. Choose a basis letter \(c\) different from the first letter of \(w\) and the inverse of its last letter. Choose a letter \(d\) different from \(c^{-1}\) and the inverse of the first letter of \(\Gamma_1\). Then \(h=c d\Gamma_1\) makes the displayed concatenation \(h^{-1}wh\) freely reduced. For a geometric certificate, one still needs an explicit \(h\) for which the arc \(\beta=b\cdot((h^{-1}\Phi h)\Gamma_1^{-1})\) and the loop \(\Gamma_1\) have representatives with \(\alpha\) that are pairwise in minimal position and have no bigon-forming polygons, including the basepoint cases of §5. One must also show that the initial segment of \(\Gamma_1\) meets the \(\beta\)-side of the innermost disk containing only \(p_4\), or that both its initial and its final segments miss that side. The free-word condition supplies the algebraic factorization. The cut word above identifies the loop in that factorization. [Preprint v2, §5 and Theorem 6.9](https://arxiv.org/html/2607.05283v2#S5)

The last part of the proof of Proposition 6.7 replaces \(\Gamma\) with \(\Gamma'\) when the two counts agree. It claims that the count for \(b\cdot\Gamma'\) increases while the count for \(b\cdot f(\Phi)\cdot\Gamma'\) stays equal to its previous value. Its specified replacement route goes from \(q\) to \(r\) and back to \(q\) before departing for \(p_5\). The construction needs a justification that the new intersections survive minimization and that the change preserves the hypotheses used to give parity to \(b\cdot\Gamma'\), including the restrictions on \(\alpha\)-\(\Gamma'\) disks in Lemma 6.6. For a member of the specialized kernel, the two counts cannot differ while both parity conditions hold. If a conjugate of the witness has the geometric proper-product certificate, Proposition 6.7 itself fails on that conjugate. In any case, Proposition 6.7 cannot hold together with the conjugacy assertion used in Theorem 6.9 for this witness. [Preprint v2, Proposition 6.7 and Theorem 6.9](https://arxiv.org/html/2607.05283v2#S6)

With its positive original-intersection hypothesis, Corollary 6.8 uses the claimed inequality of counts to conclude that the Laurent Moody polynomials have different sums of absolute coefficients, so the polynomials differ. Theorem 6.9 applies Corollary 6.8 after the claimed proper-product factorization and uses the difference to detect the braid in the unreduced Burau representation. The obstruction concerns this proof chain and leaves integral faithfulness unresolved. [Preprint v2, Corollary 6.8 and Theorem 6.9](https://arxiv.org/html/2607.05283v2#S6)

## Verification

Run `python3 notes/audit-proposition-67.py` from the repository root. The script checks the word, all four strand deletions, the four- and five-strand matrix identity at \(-1\), and the rational reduced-module certificate at 2. Lean verifies `Burau4.moody_parity_count` in `Proofs/MoodyParity.lean`. The theorem takes a list of integer crossing signs and exponents satisfying the adjacent parity relation and gives the magnitude of the evaluated sum. Its axioms are `propext`, `Classical.choice`, and `Quot.sound`. The local-system obstruction, geometric interpretation, proof dependency analysis, and diagram reading are paper arguments.
