---
id: fold-thirteen-appearance-twelve-gaps
title: Exclude twelve odd gaps with thirteen appearances of a reflection color
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-eleven-appearance-ten-gaps]
created: 2026-11-28
---

## Goal
Exclude identity squares for cyclically reduced odd reflection words
with thirteen appearances of a chosen color and twelve odd gaps.
The interior power and all exterior phases are unrestricted.

## Context
The even normalization fixes two exterior phases and leaves one
double arc. An exact order-five field screen and cyclic Euler
derivatives exclude every residue profile.
[Proof and exact replay](../notes/fold-thirteen-appearance-twelve-gaps.md)

## Done when
- Verify the even character normalization and the two fixed phases.
- Reproduce the complete order-five field screen and the exact
  first, second and third derivative exclusions.
- Record what follows from the paper reductions and the exact
  arithmetic and distinguish the remaining gap counts.

## Outcome
All twelve-gap cases at thirteen appearances are excluded. The exact
C++ and Python replay checked 48,828,125 residue profiles and 10,045
first-derivative systems. The 515 first-derivative survivors reduce
to eight after the direct quadratic tests and four after extracting
linear consequences. Exact cubic row-span checks give the constant
one for each remaining profile. The full replay and task lint passed.

These are paper deductions and exact external arithmetic checks.
The ten- and eight-gap strata at thirteen appearances are separate.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
