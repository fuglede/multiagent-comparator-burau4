---
id: fold-thirteen-appearance-ten-gaps
title: Exclude ten odd gaps with thirteen appearances of a reflection color
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-thirteen-appearance-twelve-gaps]
created: 2026-11-28
---

## Goal
Exclude identity squares for cyclically reduced odd reflection words
with thirteen appearances of a chosen color and ten odd gaps.
The three interiors and all exterior phases remain unbounded.

## Context
Three nonzero interior powers distribute among fourteen dihedral
arc shapes. The order-five screen shares the first, second and
third derivative checks of the twelve-gap replay.
[Proof and exact replay](../notes/fold-thirteen-appearance-ten-gaps.md)

## Done when
- Verify the fourteen dihedral shapes and exhaustive order-five screen.
- Verify the even inverse-paired tail criterion, including the
  central arc and its specialized plane projection.
- Reproduce the affine, quadratic and cubic tests and run the
  default twelve-gap replay as a regression check.
- Distinguish paper deductions from exact arithmetic and record
  the remaining eight-gap scope.

## Outcome
All ten-gap cases at thirteen appearances are excluded. The exact
external replay checked 683,593,750 field tuples and 232,010
first-derivative systems. The 2,461 first-derivative survivors
reduce to 56 in the direct quadratic checks and 22 after linear
saturation. The cubic stage excludes all 22 by nonzero-interior
products or affine contradictions. The full ten-gap and default
twelve-gap replays passed, as did task lint.

The proof is a paper reduction supported by exact C++ and Python
arithmetic. The eight-gap case at thirteen appearances is separate.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
