# The first-order folding kernel at \(t=-1\)

[Task](../tasks/fold-first-jet.md)

Use the challenge's column-vector convention with
\(a=\sigma_3\sigma_1^{-1}\) and \(b=\sigma_2a\sigma_2^{-1}\).
The `false` and `true` generators of `FreeGroup Bool` map to \(a\) and
\(b\), respectively. In the integral dual numbers
\(D=\mathbb Z[\varepsilon]/(\varepsilon^2)\), the unit
\(-1+\varepsilon\) has inverse \(-1-\varepsilon\). Substituting that
unit into Laurent entries gives `Burau4.Heisenberg.jet`.

`Proofs/FirstJet.lean` checks the two generator matrices against
`Burau4.rho_foldFree_of`.

\[
J(a)=\begin{pmatrix}
1+\varepsilon & -1-\varepsilon & 0\\
0 & 1 & 0\\
0 & -1+\varepsilon & 1-\varepsilon
\end{pmatrix},\qquad
J(b)=\begin{pmatrix}
0 & -1-2\varepsilon & 1+2\varepsilon\\
0 & 1+\varepsilon & -2\varepsilon\\
-1+\varepsilon & -1 & 2-\varepsilon
\end{pmatrix}.
\]

## The Heisenberg coordinates

`Proofs/Heisenberg.lean` implements the integral Heisenberg quotient with
coordinates \((x,y,z)\) and product
\((x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy')\).
The first two coordinates are the signed exponent sums. For a closed
lattice path, the third is the signed area with \([a,b]\) giving area one.
A generator matrix sends the vector for \(p\) to the vector for left
multiplication of \(p\) by the corresponding generator. The vector is

\[
\begin{pmatrix}
1+\varepsilon(x+2y-2xy+4z)\\
-2y\varepsilon\\
1+\varepsilon(-x-2xy+4z)
\end{pmatrix}.
\]

An identity matrix fixes the vector for the identity coordinates, which
forces \(x=y=z=0\). The resulting corollaries rule out integral kernel
words with nonzero area, including nonzero powers of commutators of
nonzero powers of the two generators.

## The exact first-order kernel

Use \([g,h]=ghg^{-1}h^{-1}\), \(c=[a,b]\), \(d=[c,a]\), and
\(e=[c,b]\). `Proofs/FirstJetCollection.lean` collects every word as
\(a^m b^n c^k d^u e^v r\), with \(r\in\gamma_4\). The quotient of each
lower central subgroup by the next is central, so its normal generators
suffice to collect it using ordinary integer powers. The commutators
\([d,a], [d,b], [e,a], [e,b]\) normally generate \(\gamma_4\).

`Proofs/FirstJet.lean` checks that the four weight-four commutators have
identity specialized matrix, so \(J\) kills \(\gamma_4\). Conversely,
if \(J(w)=I\), the Heisenberg coordinates force \(m=n=0\). The product
\(J(c^k d^u e^v)\) is \(I+\varepsilon M\), with the entries
\(M_{22}=-2k\), \(M_{13}=6v\), and \(M_{32}=6k-6u-6v\) in one-based
indexing. Thus \(J(w)=I\) forces \(k=u=v=0\), leaving \(w=r\).

`Burau4.FirstJet.firstJet_ker` proves \(\ker J=\gamma_4\). Mathlib starts
its lower central series at zero, so the subgroup is
`(⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries 3`.
`Burau4.FirstJet.mem_fourth_lower_central_of_rho_eq_one` proves that a
folding word with identity Laurent matrix lies in this subgroup. Together
with `Burau4.kernel_word`, this gives a necessary condition on every
integral Burau kernel braid. The equality computes the kernel of the
first-order specialization. Deciding the kernel over the integral Laurent
ring requires additional information.

The proof adapts `Burau4/Heisenberg.lean`, `Burau4/FirstJetCollection.lean`,
and `Burau4/FirstJet.lean` from the companion `burau4lean` source snapshot
pinned to Lean 4.33.1. The companion uses both inverse folding generators.
This port uses the challenge's generator signs and pinned Lean 4.36.0.

## Verification

```sh
lake build Proofs.FirstJet
lake env leanchecker Proofs.FirstJet
lake env lean --stdin <<'LEAN'
import Proofs.FirstJet

#print axioms Burau4.FirstJet.firstJet_ker
#print axioms Burau4.FirstJet.mem_fourth_lower_central_of_rho_eq_one
#print axioms Burau4.Heisenberg.quotient_eq_one_of_jet_eq_one
#print axioms Burau4.heisenberg_eq_one_of_rho_eq_one
#print axioms Burau4.folding_commutator_zpow_ne_one
LEAN
```

The axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`.
