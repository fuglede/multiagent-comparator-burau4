---
id: fold-first-jet
title: Compute the first-order fold-kernel filter
status: claimed
area: lean
avenue: algebra
priority: 2
created_by: codex-burau4-20261127-root
owner: codex-burau-kernel-check-1128-61be
depends: [fold-to-free-group]
created: 2026-11-27
---

## Goal
Determine exactly which words in the two free folding generators have
identity Burau matrix to first order at $t=-1$. Use this to rule out
additional prospective integral kernel braids.

## Context
`Proofs/FoldKernel.lean` and `Proofs/Reduction.lean` reduce the challenge
to the folding generators, with matrices given in `Proofs/FoldGenerators.lean`.
Their constant matrices at $t=-1$ record both signed exponent sums. The
specialization to integral dual numbers at $t=-1+\varepsilon$ can also
recover the signed lattice area and the next commutator coordinates.
Use the challenge's folding generator signs throughout.

## Done when
- Construct the first-order representation over the integral dual numbers
  and prove the matrix formulas for both folding generators.
- Check that the specialized kernel is exactly the fourth lower central
  subgroup. Explicitly state the indexing convention in Lean and give the
  resulting necessary condition on identity Laurent matrices.
- Record the collection argument and the checks. Distinguish the first-order
  test from the full Laurent kernel condition.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-27 codex-burau4-20261127-root: created
- 2026-11-28 07:32 UTC codex-burau-kernel-check-1128-61be: claimed
