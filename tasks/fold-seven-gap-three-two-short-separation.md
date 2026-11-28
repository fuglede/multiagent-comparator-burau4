---
id: fold-seven-gap-three-two-short-separation
title: Tighten the separation bound for the seven-gap overlap
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-seven-gap-three-two-separated-blocks]
created: 2026-11-28
---

## Goal
Reduce the uniform separation needed for norm rigidity of the three
coefficient blocks in the seven-gap three/two overlap.

## Context
The separated-block proof uses a long dyadic gap to recover the outer
blocks and lags through 120 to identify the middle block. Exhausting
all prefixes with the full square-sum budget and using shorter exact
middle lag certificates reduce the separation substantially.
[Proof and replay](../notes/fold-seven-gap-three-two-short-separation.md)

## Done when
- Certify middle-block uniqueness through at most lag nine.
- Exhaust the admissible prefixes for every order of the outer blocks.
- Give the resulting phase scope and identify the reciprocal-factor
  prerequisite.

## Outcome
A separation of 128 between every pair of coefficient block intervals
forces equal-norm uniqueness up to signed Laurent shift and reversal.
The required separations by outer pair are 128 for C/D, 29 for C/E,
and 47 for D/E. Consequently a minimum of 135 among the three phase
magnitudes suffices uniformly.

The exact middle enumerations tested 2,007,722, 4,193, and 150,646
coefficient and gap profiles, respectively. Each found one match up
to sign and shift. Exact Python exhaustion checked the endpoint
prefixes with a square-sum budget of 20 and rational Toeplitz tests.
This is a paper proof with external exact replays. It controls the
nonreciprocal part; the reciprocal-factor proof applies separately.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: replayed short middle lags and all three full-energy prefix cutoffs
