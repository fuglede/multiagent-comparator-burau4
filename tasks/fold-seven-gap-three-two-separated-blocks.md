---
id: fold-seven-gap-three-two-separated-blocks
title: Control three separated blocks in the seven-gap overlap
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-seven-gap-three-two-small-end-differences]
created: 2026-11-28
---

## Goal
Exclude nonreciprocal splitting of the three/two overlap when
the three Laurent blocks are well separated.

## Context
A quiet degree interval and Toeplitz positivity recover the two
outer blocks. Short autocorrelations recover the cyclotomic
middle block and then its position.
[Proof and controls](../notes/fold-seven-gap-three-two-separated-blocks.md)

## Done when
- Bound the quiet interval uniformly and check every outer orientation.
- Recover the middle block using exact coefficients and unit-circle roots.
- State the remaining reciprocal-factor scope.

## Outcome
For every ordering of the three blocks, a separation of 573440
gives norm uniqueness up to signed Laurent shifts and reversal.
Exact prefix products and Toeplitz matrices recover the two outer
blocks. A cluster argument using lags through 120 then recovers
the middle block, including its position and sign. Thus only the
single nonreciprocal factor can remain under the separation bound.

The paper and exact arithmetic proof controls the nonreciprocal part.
The reciprocal bound and seventh-factor exclusion apply separately.
This is an unbounded phase exclusion outside Lean.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: proved and checked all six separated-block orderings
