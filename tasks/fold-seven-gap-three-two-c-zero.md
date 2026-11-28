---
id: fold-seven-gap-three-two-c-zero
title: Exclude seven odd gaps with equal phases in the two-arc connector
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-seven-gap-three-two-unit-axis]
created: 2026-11-28
---

## Goal
Exclude identity squares at seven odd gaps with two arbitrary arcs
and a three-plus-two split of the five simple arcs, under the sole
phase condition that the two-arc connector's two phases agree.

## Context
The overlap factors into the two transported axis coordinates.
A weight-24 prefix calculation controls its nonreciprocal factors
for all sufficiently large outer differences in the other connector.
[Proof and exact replay](../notes/fold-seven-gap-three-two-c-zero.md)

## Done when
- Verify the reciprocal factor classification and seventh-root norm
  obstruction.
- Reproduce the unique length-eleven prefix and the complete finite
  modular factor checks.
- Verify the remaining split by its local norm coefficient and record
  which parts are paper deductions and exact external arithmetic.

## Outcome
All outer differences in the three-arc connector are excluded when
the two-arc connector phases agree. The exact prefix search has a
unique weight-24 pair at length eleven, yielding a uniform large
cutoff `|r| >= 14`. The smaller differences have irreducible overlap
apart from the seventh factor at `|r| = 7` and a cubic-quintic split
at `|r| = 3`. The seventh-root norm excludes the former and a
quartic angular coefficient of -7 excludes the latter.

The factor reduction and norm inequalities are paper arguments.
The dependency-free Python replay and task lint passed. The
result permits arbitrary phases in the three-arc connector and
arbitrary internal lengths and powers in both multiple arcs.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
