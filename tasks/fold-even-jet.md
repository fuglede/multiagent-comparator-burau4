---
id: fold-even-jet
title: Identify the joint specialization kernel on the parity cover
status: claimed
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-burau-review-1127-a7c9
depends: [fold-to-free-group, modular-witnesses]
created: 2026-11-28
---

## Goal

Identify the common kernel of the folding representation at $t=-1$ and
at $t=1+\epsilon$ over the integral dual numbers. Turn the calculation into
a new necessary condition on integral kernel words.

## Context

Let $E$ be the index-four subgroup of the free folding group with both
free exponent sums even. The specialization at $-1$ records the two
integral exponent sums. At $1+\epsilon$, the image of $E$ has identity
constant matrix, so derivatives add. Five Schreier generators and a
determinant of 64 identify the common kernel with $[E,E]$.
The paper proof and exact checks accompany the proposal.
[Proof and replay](../notes/fold-even-jet.md)

## Done when

- Give Lean definitions for the exponent-parity subgroup and the two
  specializations in the challenge's folding signs.
- Check the Schreier generation, the matrix calculation, and the exact
  common-kernel equality. Deduce that every identity Laurent folding
  matrix has word in the commutator subgroup of the parity subgroup.
- Record the comparison with the first-order filter at $-1$, with
  explicit words and reproducible verification.

## Outcome

<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-28 07:45 UTC codex-burau-review-1127-a7c9: claimed
