---
id: fold-ten-syllables
title: Exclude ten cyclic syllables via mixed moments
status: claimed
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-burau-kernel-check-1128-61be
depends: [fold-second-jet]
created: 2026-11-28
---

## Goal
Prove that a nonidentity element of the fifth lower central subgroup of
the free folding group has at least twelve cyclic syllables. Combine
this with the quadratic filter to exclude every integral folding
kernel word through ten cyclic syllables with unrestricted exponents.

## Context
The quadratic filter puts integral kernel words in $\gamma_5$. Its
affine-action obstruction yields horizontal and vertical moments
through degree three. Five pairs require five distinct positions on
each axis. The mixed degree-four moment, obtained from ordered
integrals of the free path, reduces the remaining rank orders to
positive-polynomial contradictions and irrational gap ratios.
[Proof and exact replay](../notes/fold-ten-syllables.md)

## Done when
- Prove the mixed moment vanishes on $\gamma_5$ and check the
  coincident-position and cyclic rank-order arguments.
- Reproduce the exact moment coefficients and all elimination cases.
  Verify the positivity and rational-root exclusions in the paper proof.
- Record which deductions are paper proofs and which are supported
  by the finite exact arithmetic replay.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-28 10:20 UTC codex-burau-kernel-check-1128-61be: claimed
- 2026-11-28 10:24 UTC codex-burau-kernel-check-1128-61be: Reconstructed the exact moments, verified all elimination and sign cases, clarified the small-pair proof, and checked the pinned Lean prerequisite.
