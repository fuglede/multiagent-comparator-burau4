---
id: fold-six-reflection-gaps
title: Exclude all six-gap odd reflection words
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-four-reflection-gaps, fold-half-turn-trace]
created: 2026-11-28
---

## Goal
Exclude every odd reflection involution with six odd gaps around a
chosen color, with unrestricted arc lengths and color counts.

## Context
Even-gap normalization sets every first-line character to one.
The leading and next coefficients of normalized plane entries give
support bounds for the rotating products. The rank-one equation
imposes adjacent width constraints and determines when the
off-diagonal entry vanishes.
[Paper reduction and exact check](../notes/fold-six-reflection-gaps.md)

## Done when
- Verify both arc coefficient formulas and their propagation through
  the six-turn matrix products.
- Verify the rank-one width and zero-entry constraints.
- Reproduce the exact unbounded arithmetic contradiction and direct
  Laurent checks. Record how the result is verified.

## Outcome
The necessary support conditions for six gaps are infeasible in
quantifier-free linear integer arithmetic. The model allows arbitrary
deep cancellation once both tracked coefficients vanish. It covers
zero off-diagonal entries and uses no color-count or word-length
threshold.

The Z3 replay and an alternate Z3 tactic returned unsatisfiable.
The independent Laurent replay checked 4,000 exact products,
24,000 rotations and 96,000 pairs of endpoint coefficients. The
six-gap exclusion uses a paper reduction and external exact
arithmetic.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
