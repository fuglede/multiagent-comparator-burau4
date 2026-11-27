# Four-strand Burau challenge

## Goal

Settle faithfulness of the reduced Burau representation of the Artin braid group \(B_4\) over \(\mathbb Z[t,t^{-1}]\). [Challenge.lean](Challenge.lean) gives two alternative Lean targets. The faithful target asks for injectivity. The unfaithful target asks for a nonidentity braid whose matrix is the identity. A solution discharges one target against its Lean Comparator configuration.

Faithfulness is established for three strands, and Bigelow gave an explicit kernel braid for five strands. These cases provide tests for the matrix and braid-word conventions. [Gibson–Williamson–Yacobi, Proposition 3.3](https://arxiv.org/abs/2310.02403), [Bigelow, Theorem 1.2](https://arxiv.org/abs/math/9904100).

## Avenues

### Avenue `algebra` — Reduce to two matrices

Formalize the split map \(B_4\to B_3\) identifying \(\sigma_1\) with \(\sigma_3\), its rank-two free kernel, and detection of the image of a Burau kernel braid in \(B_3\). This reduces the challenge to injectivity of the free-group map defined by two concrete matrices. The cube powers already generate a free group. Work on the original generators must control smaller nonzero powers in reduced syllable words. Check the reduced and unreduced kernels agree so results in either convention transfer to the challenge. [Alperin–Farb–Noskov, §4](https://www.math.uchicago.edu/~farb/papers/pong.pdf), [Witzel–Zaremsky](https://arxiv.org/abs/1304.7923).

### Avenue `topology` — Audit the point-pushing argument

Bharathram–Birman–Brendle’s preprint claims faithfulness by reducing to Brunnian braids and applying Proposition 6.7. The proposition asks for a fifth-strand push that gives two parity-satisfying arcs with unequal geometric intersection numbers. Under its parity condition, the crossing count is the absolute value of the Moody polynomial at \(t=-1\). If the four-strand braid has identity Burau image at that specialization, the two specialized Moody values have equal absolute values for every admissible push. Simultaneous parity then forces equal crossing counts. This obstructs the step on the specialized kernel, including after conjugation. The audit should certify a concrete braid's geometric proper-product hypothesis and relate its combinatorial counts to geometric intersection. Corollary 6.8 and Theorem 6.9 depend on the step in the preprint. [Bharathram–Birman–Brendle, arXiv:2607.05283v2, §§4–6](https://arxiv.org/html/2607.05283v2#S6).

### Avenue `search` — Constrain and test kernel candidates

Use the permutation specialization, the determinant, and known root-of-unity constraints to derive necessary conditions on integral kernel braids. Replay explicit kernel words over \(\mathbb F_2\), \(\mathbb F_3\), and \(\mathbb F_5\) and compare their integral Laurent matrices. Calibrate the arc-pair method on Bigelow’s five-strand example and reproduce a bounded four-strand search. A candidate for unfaithfulness must have identity matrix over the full integral Laurent ring and a certificate of braid nontriviality. [Dlugie, Corollary 1.4](https://msp.org/agt/2024/24-5/agt-v24-n5-p13-p.pdf), [Cooper–Long, modulo 2](https://web.math.ucsb.edu/~long/pubpdf/modtwo.pdf), [Cooper–Long, modulo 3](https://arxiv.org/abs/math/9810191), [Gibson–Williamson–Yacobi, modulo 5](https://arxiv.org/abs/2310.02403), [Fullarton–Shadrach](https://arxiv.org/abs/1610.04648).

## Evidence and review

Use the [task workflow](tasks/README.md) for proposals and reviews. Record the exact statement, conventions, source version, and checks in each outcome. Label Lean proofs, paper arguments, exact computations, bounded searches, and conjectures so contributors can tell which dependencies still need proof. Use the appropriate Comparator configuration for any submitted resolution.
