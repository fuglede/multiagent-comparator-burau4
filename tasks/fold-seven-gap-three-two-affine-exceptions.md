---
id: fold-seven-gap-three-two-affine-exceptions
title: Reduce remaining seven-gap three/two phases to finitely many lines
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-seven-gap-three-two-unit-axis]
created: 2026-11-28
---

## Goal
Reduce the possible seven-gap three/two identity squares to a finite
union of rational affine lines in the two connector phase differences.

## Context
A uniform bound on the squared coefficients of the overlap gives
finitely many linear patterns for any polynomial with its norm.
A toric common-root theorem controls noncyclotomic reciprocal
factors. [Proof and exact controls](../notes/fold-seven-gap-three-two-affine-exceptions.md)

## Done when
- Prove that two nonreciprocal factors require an affine exceptional line.
- Apply the common-root theorem to the fixed overlap and its reciprocal.
- Classify and exclude the remaining cyclotomic factor assignment.

## Outcome
All identity-square candidates in the three/two split lie over a
finite union of rational affine lines. The bounded support proof
handles nonreciprocal splitting, and the Bombieri–Masser–Zannier
theorem controls noncyclotomic reciprocal factors. The only possible
cyclotomic factor is the simple seventh cyclotomic polynomial, whose
assignment to an axis coordinate violates the norm test.

This is a paper reduction with passing exact coefficient and inequality
controls outside Lean. The exceptional lines remain to be computed and
tested.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: recorded the affine line reduction and checked the arithmetic controls
