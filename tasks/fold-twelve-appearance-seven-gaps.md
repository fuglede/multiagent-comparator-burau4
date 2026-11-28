---
id: fold-twelve-appearance-seven-gaps
title: Exclude seven odd gaps with twelve appearances of a reflection color
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-twelve-appearance-nine-gaps]
created: 2026-11-28
---

## Goal
Exclude identity squares for cyclically reduced odd reflection words
with twelve appearances of a chosen color and seven odd gaps.
Allow arbitrary lengths for all gaps.

## Context
Five nonzero interior powers distribute among thirty-eight dihedral
arc shapes. The shared residue and derivative replay uses a parameter
of order five for the seven-gap case. Final rational row-span checks
exclude every remaining profile.
[Proof and exact replay](../notes/fold-twelve-appearance-seven-gaps.md)

## Done when
- Verify the enumeration of thirty-eight dihedral shapes and all
  field residue profiles.
- Verify the affine first derivative, inverse-paired tail test,
  quadratic saturation, and degree-three product certificates.
- Reproduce both modes of the shared replay and record the
  distinction between paper deductions and exact external checks.

## Outcome
All seven-gap cases at twelve appearances are excluded. The
paper argument reduces the problem to the arc shapes and
excludes inverse-paired tails by the determinant-one plane argument.

The external order-five replay checked 1,855,468,750 residue tuples
and 1,013,492 first-derivative systems. Of the 4,887 profiles reaching
the second derivative, 83 passed the immediate quadratic checks
and 37 remained after saturation. Exact third-derivative
row-span certificates exclude all 37. The default nine-gap
replay and the new seven-gap mode were both checked.

These are paper deductions and exact external computations.
The seven-gap scope is the final gap stratum at twelve appearances.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
