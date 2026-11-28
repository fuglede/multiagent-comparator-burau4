---
id: fold-twelve-primitive-gaps
title: Exclude twelve-syllable kernel words of primitive span at most 200
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-twelve-gamma-six]
created: 2026-11-28
---

## Goal
Exclude nonidentity twelve-syllable integral folding kernel words
whose successive sorted height gaps, after dividing by their gcd,
sum to at most 200 on either axis. Deduce an 804-letter lower bound
for any remaining twelve-syllable kernel word.

## Context
The existing twelve-syllable reduction excludes repeated heights and
the zero degree-five class. Its mixed constraints give three binary
quadratics for the affine barycentric numerator. At each primitive
gap tuple the stripped determinant is a cubic, and exact cross-product
tests retain all possible common roots. An exhaustive replay leaves
1,521 half-turn profiles, which belong to the excluded lower-central
stratum, and three noncentral profiles with nonzero opposite cubic
moment. [Argument and replay](../notes/fold-twelve-primitive-gaps.md)

## Done when
- Verify that rescaling the two height axes and canonicalizing the
  ranks preserve the necessary conditions and the exclusions.
- Check the exact determinant search over every positive primitive
  gap tuple with sum at most 200 and every canonical rank, including
  the coefficient bounds and the modular cross-product filter.
- Reconstruct all rational projective numerators and verify the
  opposite moment failures and the lower-central half-turn argument.
- Record the primitive span, primitive gap, and letter bounds. Distinguish
  the Lean prerequisites from the paper deductions and finite replay.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
