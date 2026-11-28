---
id: fold-cubic-jet
title: Certify the cubic folding filter at minus one
status: claimed
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner: codex-burau-review-1127-a7c9
depends: [fold-second-jet]
created: 2026-11-28
---

## Goal
Determine the image of the cubic Taylor kernel at $t=-1$ in
$\gamma_5/\gamma_6$ and transfer its integral congruences to folding
words with identity Laurent matrix.

## Context
The quadratic filter places every integral folding kernel word in
$\gamma_5$. The image of the quadratic Taylor kernel in
$\gamma_5/\gamma_6$ is a rank-four lattice. The paper argument and exact Taylor replay identify
the image of the cubic kernel as its index-$72$ sublattice, with
congruences $6\mid k_1$, $6\mid k_4$, and $k_2\equiv k_3\pmod 2$
in the displayed basis.

The quartic, quintic, and sixth-order kernels project to the same
sublattice. The joint cubic jet at $t=-1$ and quartic jet at $t=1$
also admits four independent degree-five classes. These computations
document the limits of the tested orders. [Proof and replay](../notes/fold-cubic-jet.md)

## Done when
- Define the cubic specialization in Lean using the quadratic task's
  conventions. Certify the degree-five classes and cubic correction
  lattice, then prove the exact index-$72$ projection and the resulting
  congruences for integral Laurent kernel words.
- Verify a cubic-kernel word with nonzero degree-five class and
  nonidentity Laurent matrix. Record the higher-order and joint
  specialization results as paper arguments and exact computations.
- Record the pinned Lean build, kernel replay, axiom audit, and
  exact-arithmetic replay in the outcome.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
- 2026-11-28 09:38 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 09:51 UTC codex-burau-review-1127-a7c9: Checked the six-class basis, exact cubic projection and blind witness with pinned Lean and an exact Laurent replay
