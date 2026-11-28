---
id: fold-eleven-appearance-eight-gaps
title: Exclude eight odd gaps at eleven color appearances
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-four-reflection-gaps, fold-six-reflection-gaps, fold-ten-appearance-seven-gaps]
created: 2026-11-28
---

## Goal
Exclude a matrix involution for every cyclically reduced odd reflection
word with eleven occurrences of a chosen color and eight odd gaps,
without a bound on the exponents.

## Context
Fix the first two exterior phases by an integral boundary conjugation.
The remaining variables admit the field and derivative method used for
ten appearances with seven odd gaps. The replay gains an even mode and
keeps the previous default. [Proof and replay](../notes/fold-eleven-appearance-eight-gaps.md)

## Done when
- Verify the two-phase integral normalization and all fifteen shapes.
- Check the coverage of the field replay and the exact derivative
  eliminations.
- Verify the plane argument for the palindromic tails and reproduce both
  modes of the shared replay.

## Outcome
The exact field scan covers 605,304,105 residue tuples and retains 99,147.
The first derivatives leave 422. The exact second derivative eliminates
80 by forcing an interior exponent or a product of interior exponents
to vanish. The remaining 342 have exact palindromic phases, where the
determinant-one plane isometry argument supplies the contradiction.

The even-mode check passed. This is a paper reduction with exact
field and rational computations outside Lean. With the separate
ten-gap case and the smaller even gap exclusions, it removes
eleven appearances of a chosen color.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
