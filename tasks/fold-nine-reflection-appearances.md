---
id: fold-nine-reflection-appearances
title: Exclude nine appearances of a reflection color
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-four-reflection-gaps, fold-six-reflection-gaps, fold-half-turn-trace]
created: 2026-11-28
---

## Goal
Exclude an identity square for every cyclically reduced odd
reflection word in which a chosen color appears exactly nine times,
without imposing a length bound.

## Context
The existing even-gap exclusions leave eight odd gaps and one even
gap. The two available phase changes normalize the first two exterior
powers to zero. A finite-field screen followed by characteristic-zero
cyclotomic derivatives handles the remaining unbounded phases.
[Proof and replays](../notes/fold-nine-reflection-appearances.md)

## Done when
- Verify both normalization steps and preservation of integrality.
- Reproduce the order-eleven phase screen with full residue coverage.
- Reproduce the rational row reductions and verify that they force
  the actual interior exponent to vanish.

## Outcome
The exact field scan checked 19,487,171 residue tuples. The 1,331
survivors have zero interior residue and three free palindromic
phases. In characteristic zero, the exact first logarithmic
derivatives at a primitive eleventh root force the actual interior
exponent to be zero for every surviving profile. This contradicts
the nonempty even gap and excludes nine appearances.

The case proof uses exact field enumeration and rational row
reduction outside Lean. Both packaged replays passed.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
