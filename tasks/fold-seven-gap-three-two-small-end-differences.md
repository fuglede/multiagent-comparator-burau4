---
id: fold-seven-gap-three-two-small-end-differences
title: Exclude small nonzero end differences in the seven-gap three/two split
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-seven-gap-three-two-finite-search]
created: 2026-11-28
---

## Goal
Exclude the seven-gap three/two connector split when the longer
connector has outer phase difference between two and seven in
absolute value, with the shorter phase difference and both
interior words unrestricted.

## Context
The two-block norm product constrains low and high coefficient
prefixes. A quiet interval makes the remaining low norm lags
an autocorrelation, giving an exact Toeplitz positivity test.
[Proof and replay](../notes/fold-seven-gap-three-two-small-end-differences.md)

## Done when
- Verify the reciprocal-factor exclusions for all six fixed end differences.
- Check both directions of all six unbounded prefix cutoffs.
- Replay the finite phase pairs between those cutoffs.

## Outcome
Exact algebraic power tests find no noncyclotomic reciprocal factors.
The Toeplitz prefix exclusions give lengths between 25 and 58 and
cover both directions of the unbounded short-connector difference.
The finite replay excludes all 1,326 phase pairs in the residual box.
Both interior words remain unrestricted in this result.

The proof uses paper deductions and exact external arithmetic.
The replay and task lint passed.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: checked twelve prefix tails, six reciprocal polynomials, and all finite pairs
