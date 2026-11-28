---
id: fold-ten-appearance-seven-gaps
title: Exclude seven odd gaps at ten color appearances
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-five-reflection-gaps, fold-half-turn-trace]
created: 2026-11-28
---

## Goal
Exclude an involution for every cyclically reduced odd reflection word
with ten occurrences of a chosen color and seven odd gaps, without a
length bound.

## Context
Three nonzero interior powers are distributed over seven normalized
arcs. The twelve rotation classes admit complete residue checks with
nine phase variables. First and second Euler derivatives recover
necessary equations on the actual integers from those residue profiles.
[Proof and replay](../notes/fold-ten-appearance-seven-gaps.md)

## Done when
- Verify the odd-gap phase normalization and all twelve count shapes.
- Reproduce the exact field screen and first- and second-derivative
  eliminations.
- Verify the unbounded palindromic-tail argument for every remaining
  profile of the one-four-copy shape.

## Outcome
The exact order-seven checks cover 484,243,284 residue tuples and keep
71,208. The first derivatives leave 419 profiles. Every one of the
70 second-derivative profiles forces an interior exponent or product
of interior exponents to be zero. The remaining 349 first-derivative
profiles have exact palindromic tails. A determinant-one plane
isometry argument eliminates all of them.

The full replay passed. This is a paper reduction with exact
field and rational computations outside Lean. Together with the
separate nine-gap result and the smaller gap exclusions, it removes
ten appearances of a chosen color.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
