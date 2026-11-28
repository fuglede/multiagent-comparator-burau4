# Meet-in-the-middle search for projective Burau row collisions

[Task](../tasks/fold-projective-row.md) · [Single-entry criterion](single-entry-search.md)

This search uses the first two entries of the third row as a test for a commutator with the three-puncture subdisk twist. It compares projective row signatures of pairs of shorter folding words and checks any surviving pair over the full Laurent ring. At half-length radius 18 it excludes every non-peripheral double-zero row of reduced length at most 36 and finds no kernel witness.

## The commutator test

Use the challenge folding basis \(a=\sigma_3\sigma_1^{-1}\), \(b=\sigma_2a\sigma_2^{-1}\) and write \(W(w)=\rho(\operatorname{foldFree}(w))\). Let \(D=(\sigma_2\sigma_1)^3\) and \(c=(1,1+t,1+t+t^2)^{\mathsf T}\). The exact matrices from the single-entry argument give
\[
\rho(D)=t^3 I+(1-t)c e_3^{\mathsf T},
\qquad
Jc=-(1+t)(1+t^2)e_3,
\]
where \(J\) is the scaled Squier form, \(W^*JW=J\), and \(*\) is transpose with \(t\mapsto t^{-1}\). Directly, \(\det J=-(1+t)(1+t^2)\ne0\).

Suppose \(e_3^{\mathsf T}W=\lambda e_3^{\mathsf T}\). Work in \(\mathbb Q(t)\) for the matrix calculation. Then \(\lambda\ne0\) by invertibility. The isometry property and \(Jc\) give
\[
J Wc=(W^{-1})^*Jc=\overline{\lambda}^{-1} Jc,
\qquad Wc=\overline{\lambda}^{-1}c.
\]
Applying \(e_3^{\mathsf T}\) to this identity and using \(e_3^{\mathsf T}c=1+t+t^2\ne0\) gives \(Wc=\lambda c\). Thus \(W\) commutes with \(c e_3^{\mathsf T}\) and with \(\rho(D)\). Conversely, if \(W\) commutes with \(\rho(D)\), apply \(Wc e_3^{\mathsf T}=c e_3^{\mathsf T}W\) to \(e_1,e_2\) to get the two row zeros. These calculations establish the identity over the original Laurent ring because it embeds in \(\mathbb Q(t)\).

Write \(\theta=(\mu\tau)^3\) for conjugation by \(D\) on folding words, where \(\mu\tau\) sends \(a\mapsto b\), \(b\mapsto a^{-1}b\). The Artin commutator \([D,\operatorname{foldFree}(w)]\) is the folding word \(\theta(w)w^{-1}\). Put \(L=b^{-1}aba^{-1}\), denoted `BabA` in the scripts. Substitution on the free generators gives \(\theta^2=\operatorname{Ad}(L)\) and \(\theta(L)=L\). The cyclically reduced word \(L\) has no proper power root. Its free-group centralizer is therefore \(\langle L\rangle\). It follows that the braid commutator is trivial exactly when \(w\in\langle L\rangle\). An exact double-zero row for any other word would produce a genuine integral Burau kernel braid. The script independently checks
\[
e_3^{\mathsf T}W(L)=t^{-4}e_3^{\mathsf T}.
\]

## Projective meet in the middle

Split a reduced word of length at most \(2r\) as \(uv^{-1}\) with \(|u|,|v|\le r\). Its row has both test entries zero exactly when \(e_3^{\mathsf T}W(u)\) and \(e_3^{\mathsf T}W(v)\) are projectively equal over \(\mathbb Q(t)\), since right multiplication by \(W(v)\) is invertible.

Left multiplying either half by a power of \(L\) scales its row by a Laurent unit. It suffices to represent each coset of the form \(\langle L\rangle u\) by one shortest freely reduced word. In `aAbB` notation reserve words beginning with `Ba` or `aBA` for reduction. To see that the remaining words are unique shortest representatives, compare a reduced word \(u\) with \(L^k u\). Cancellations are the common initial letters of \(u\) and the reduced word \(L^{-k}\). At least three common initial letters allow a reduction using one power, so a shortest representative cannot start with `Bab` or `aBA`. Exactly two common initial letters yield a same-length tie between `Ba` and `aB` by cancelling against one power. We choose `aB`. For a retained word the overlap with any nonzero power is at most two, so larger absolute powers strictly lengthen it. This also shows that every word in the radius-\(r\) ball has a retained representative of length at most \(r\).

If two retained representatives give an exact projective collision, they are distinct cosets. Their difference word therefore gives a nonidentity commutator by the preceding argument. Conversely, a projective collision between any two words from distinct cosets remains a collision when both are replaced by the retained representatives. Thus a collision-free result at radius \(r\) excludes all non-peripheral double-zero rows of reduced length at most \(2r\). Since \(W(L^k)\) has row eigenvalue \(t^{-4k}\), an integral kernel word in \(\langle L\rangle\) is trivial. This gives the same lower bound for an integral kernel word.

## Exact computation

At \(t=3\) modulo \(65{,}521\), normalize each nonzero row by its first nonzero coordinate and assign a unique 32-bit projective key. No row specializes to zero because the folding matrices remain invertible. A precomputed inverse table makes each key calculation constant time. The code packs the key and a 32-bit free-word index into one 8-byte record and sorts records by key. A partition selects keys by residue, so equal keys always meet in the same partition.

Rows sharing the first key are compared again at \(t=5\) modulo \(1{,}000{,}000{,}007\). The two signatures are exact consequences of Laurent projective equality, so a mismatch certifies non-equality over the Laurent ring. Every pair surviving both tests is checked by exact Laurent cross products. For a surviving exact collision, the verifier computes \(\theta(uv^{-1})(uv^{-1})^{-1}\) by free reduction and checks the Artin and folding matrix expansions of the commutator.

| Half-length radius | Representatives | Collisions at first modulus | Collisions at both moduli | Exact nonidentity candidates |
| ---: | ---: | ---: | ---: | ---: |
| 15 | 25,509,168 | 147,648 | 0 | 0 |
| 18 | 688,747,536 | 60,336,447 | 0 | 0 |

The unpruned radius-six calibration computed all 1,457 Laurent rows independently. It reproduced 179 two-modulus collisions, each an exact projective collision within a coset \(\langle L\rangle u\) and with identity commutator. Canonicalization leaves 1,296 representatives at that radius and no collisions.

The radius-18 run used four partitions with about 1.4 GB peak packed storage and took 92 seconds. Its two-modulus separation excludes nonidentity integral kernel words through length 36. The constant specialization at \(t=-1\) forces both exponent sums to vanish, so the reduced length of any kernel word is even and the bound extends to 37. The mathematical deductions use the finite exact computation.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic notes/fold-projective-row.cpp -o /tmp/burau-projective-row
/tmp/burau-projective-row 6 1 full > /tmp/burau-projective-row-pairs-full6.txt 2> /tmp/burau-projective-row-counts-full6.txt
python3 notes/fold-projective-row.py /tmp/burau-projective-row-pairs-full6.txt --expected 179 --calibrate 6
/tmp/burau-projective-row 15 1 > /tmp/burau-projective-row-pairs-15.txt 2> /tmp/burau-projective-row-counts-15.txt
python3 notes/fold-projective-row.py /tmp/burau-projective-row-pairs-15.txt --expected 0
/tmp/burau-projective-row 18 4 > /tmp/burau-projective-row-pairs-18.txt 2> /tmp/burau-projective-row-counts-18.txt
python3 notes/fold-projective-row.py /tmp/burau-projective-row-pairs-18.txt --expected 0
```

## Lean verification

`Burau4.SingleEntry.rho_commutes_disk_iff` proves the matrix commutation test directly over the integral Laurent ring. It uses the adjugate to cancel the Squier form and the domain structure to cancel nonzero scalars. `fold_commutes_disk_iff` identifies the braid centralizer inside the folding group. The Heisenberg image of the peripheral word has central height one, so the free-group common-root theorem forces it to generate the whole centralizer. The same image detects all nonzero powers in `rho_peripheral_power_eq_one_iff`.

`faithful_iff_row_powers` and `faithful_iff_projective_separation` express the resulting faithfulness criteria. `unfaithful_of_row_collision` constructs a kernel braid from equal Laurent cross products for words in distinct peripheral cosets. `kernel_word_eq_one_of_row_ball` checks the half-ball deduction and the parity step, conditional on projective separation on that ball. The canonical enumeration and its finite separation counts are supplied by the external replay above.

```sh
lake build Proofs.SingleEntry
lake env leanchecker Proofs.SingleEntry
lake env lean --stdin <<'LEAN'
import Proofs.SingleEntry

#print axioms Burau4.SingleEntry.fold_commutes_disk_iff
#print axioms Burau4.SingleEntry.rho_peripheral_power_eq_one_iff
#print axioms Burau4.SingleEntry.faithful_iff_row_powers
#print axioms Burau4.SingleEntry.faithful_iff_projective_separation
#print axioms Burau4.SingleEntry.unfaithful_of_row_collision
#print axioms Burau4.SingleEntry.kernel_word_eq_one_of_row_ball
LEAN
./scripts/check
```
