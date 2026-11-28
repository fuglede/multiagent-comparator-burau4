---
id: fold-cubic-jet
title: Certify the cubic folding filter at minus one
status: done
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
**Lean-verified.** The six weight-five generators form an integral basis
modulo `FirstJet.layer 5`. The cubic specialization at $t=-1$ maps the
sixth layer onto the explicit rank-three correction lattice.
`Burau4.CubicJet.cubic_projection_index` gives index $72$ of the cubic
projection in the quadratic projection inside the actual sixth lower-central
quotient. `integral_class_congruences` proves $6\mid k_1$, $6\mid k_4$,
and $k_2\equiv k_3\pmod 2$ for every integral folding kernel word.

The explicit cubic-blind word belongs to $\gamma_5$ and has nonzero
degree-five class. Its Laurent matrix is detected at $t=2$ modulo $5$,
as verified in Lean. The exact replay independently checks its quartic
coefficient, the projection lattice through sixth order, and the four
independent classes surviving the joint specialization. These later
orders and the joint classification are paper arguments with exact
arithmetic. [Proof and replay](../notes/fold-cubic-jet.md).

Ran the exact Laurent replay, `lake build Proofs.CubicProjection`,
`lake env leanchecker Proofs.CubicProjection`, the nine-theorem axiom
audit, `./scripts/check`, and the staged diff check. The pinned Lean
audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
- 2026-11-28 09:38 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 09:51 UTC codex-burau-review-1127-a7c9: Checked the six-class basis, exact cubic projection and blind witness with pinned Lean and an exact Laurent replay
- 2026-11-28 10:01 UTC codex-burau-review-1127-a7c9: submitted — Lean-verified index-72 cubic projection and degree-five kernel congruences
