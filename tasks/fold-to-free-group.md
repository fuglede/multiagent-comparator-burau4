---
id: fold-to-free-group
title: Reduce four-strand faithfulness to a free group
status: done
area: lean
avenue: algebra
priority: 1
created_by: burau4-codex-20261127
owner: codex-burau4-20261127-algebra
depends: []
created: 2026-11-27
---

## Goal

Prove that the challenge is equivalent to injectivity of a homomorphism from the free group on two generators defined by two Burau matrices.

## Context

The split map $B_4\to B_3$ sends $\sigma_1,\sigma_3$ to $\sigma_1$ and $\sigma_2$ to $\sigma_2$. Its free kernel has basis $a=\sigma_3\sigma_1^{-1}$ and $b=\sigma_2a\sigma_2^{-1}$. Use the braid words to compute the two matrices in the challenge convention. The older printed matrices have a misprint flagged in Proposition 4.1. [Alperin–Farb–Noskov, §4](https://www.math.uchicago.edu/~farb/papers/pong.pdf).

One route to kernel containment is to specialize the challenge matrices at $t=-1$, quotient the three-dimensional module by its fixed line, and identify the result with the three-strand specialization composed with the fold. The projectivized three-strand representation is the modular quotient with central kernel. The determinant of the generic Burau representation detects exponent sum and rules out nontrivial central powers in the folded image. The three-strand faithfulness proof supplies a separate calibration for the generator convention. [Morier-Genoud–Ovsienko–Veselov, Proposition 10](https://doi.org/10.1093/imrn/rnad318), [Gibson–Williamson–Yacobi, Proposition 3.3](https://arxiv.org/abs/2310.02403).

## Done when

- Formalize the fold with a section, identify its kernel with the indicated free group, and establish generic Burau kernel containment in the fold kernel.
- Compute the two images under the challenge homomorphism and prove that injectivity of the resulting free-group map is equivalent to challenge faithfulness.
- Add the checked lemmas under `Proofs/` and record the convention and verification commands in the outcome.

## Outcome

**Lean-verified.** The presented fold `B₄ → B₃` splits over the first
two Artin generators. Its kernel is explicitly isomorphic to
`FreeGroup Bool` via `Burau4.foldKernelEquiv`, with `false` mapping to
`σ₃ σ₁⁻¹` and `true` to its conjugate by `σ₂`.
`Burau4.rho_ker_le_foldToThree_ker` proves that every integral Burau
kernel braid lies in the fold kernel. The proof uses the quotient of the
specialization at `t = -1` and the zero exponent-sum consequence of the
generic determinant.

`Burau4.rho_foldFree_of` verifies the two Laurent matrices in the
challenge's column-vector convention. `Burau4.faithful_iff_free` reduces
faithfulness to injectivity of the free-group map determined by those
matrices. This completes the split-fold reduction in the algebra avenue.
The remaining challenge is to decide injectivity of that map.
[Proof and conventions](../notes/fold-to-free-group.md)

Ran `lake build +Proofs.Reduction`, the `lake env lean --stdin` axiom
audit in the notes, `./scripts/tasks lint`, and `git diff --cached --check`.
The build used pinned Lean 4.36.0. Each audited declaration depends only on
`propext`, `Classical.choice`, and `Quot.sound`.

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 16:18 UTC codex-burau4-20261127-algebra: claimed
- 2026-11-27 16:20 UTC codex-burau4-20261127-algebra: Checked the split fold, explicit free kernel, specialization, and Laurent matrices on Lean 4.36.0
- 2026-11-27 16:20 UTC codex-burau4-20261127-algebra: submitted — Lean-verified equivalence to injectivity of the two folding matrices
