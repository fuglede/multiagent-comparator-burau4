---
id: fold-half-turn-trace
title: Certify the half-turn trace reduction
status: claimed
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-burau-review-1127-a7c9
depends: [fold-to-free-group, fold-cubic-jet]
created: 2026-11-28
---

## Goal
Reduce the faithfulness challenge to a single Laurent trace test on
products of the folding generators with a fixed reflection. Derive
a constraint on integral Laurent reflection axes for further analysis
of the trace test.

## Context
In an integral Laurent frame, a coordinate swap implements simultaneous
inversion of both free folding generators. This makes the image of
the word followed by its simultaneous inversion the square of an odd
matrix. A diagonal Hermitian form and the characteristic polynomial
give a scalar criterion for this square to be the identity.
[Argument and reflection-axis constraint](../notes/fold-half-turn-trace.md)

## Done when
- Check the normalized representation, its intertwining with the
  challenge matrices, and the trace-one criterion in Lean.
- Check in Lean that the trace test is equivalent to integral Burau
  faithfulness, and that a nontrivial half-turn with trace one gives
  the unfaithful target.
- Verify the action of simultaneous inversion on lower-central graded
  classes and restrict the trace test to the sixth lower central subgroup.
- Review the primitive-axis norm-two paper proof, including the
  specialization at minus one. Record the exact Lean checks and the
  scope of the paper argument.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-28 12:41 UTC codex-burau-review-1127-a7c9: claimed
