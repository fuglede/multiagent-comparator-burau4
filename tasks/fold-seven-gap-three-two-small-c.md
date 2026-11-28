---
id: fold-seven-gap-three-two-small-c
title: Exclude small phase differences in the two-arc connector at seven gaps
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-seven-gap-three-two-c-zero]
created: 2026-11-28
---

## Goal
Exclude identity squares at seven odd gaps with two arbitrary arcs
and a three-plus-two split of the simple arcs whenever the two-arc
phase difference has absolute value between one and seven.

## Context
At fixed short difference the Laurent overlap has two separated
blocks for large outer differences. An exact prefix and Toeplitz
positivity check determines its nonreciprocal factors. The same
argument applies to both signs of the short difference.
[Proof and exact replay](../notes/fold-seven-gap-three-two-small-c.md)

## Done when
- Verify reciprocity and the seventh-factor coordinate obstruction.
- Reproduce the fourteen full-weight prefix cutoffs and check every
  finite remainder by modular factor degrees and exact norms.
- Record the unlimited lengths, phases, and internal arc powers
  in Outcome and distinguish the paper and arithmetic results.

## Outcome
All positive and negative short differences of magnitude one through
seven are excluded. Combined with the equal-phase task, this covers
every short difference of absolute value at most seven, with all
outer differences and both long arcs unrestricted.

The exact Python replay verified fourteen Toeplitz prefix cutoffs
and 448 finite overlap profiles. Seven finite profiles split off
only the seventh cyclotomic factor. The other six split profiles
give strictly negative Gram norms. The magnitude-seven prefix
cutoffs were also found independently by the fixed short-phase
computation.

The Laurent factor reduction, valuation arguments, and axis
obstructions are paper deductions. The self-contained replay with
the equal-phase arithmetic dependency and task lint passed.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
