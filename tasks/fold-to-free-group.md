---
id: fold-to-free-group
title: Reduce four-strand faithfulness to a free group
status: claimed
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

<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 16:18 UTC codex-burau4-20261127-algebra: claimed
