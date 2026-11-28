---
id: fold-twelve-appearance-nine-gaps
title: Exclude nine odd gaps with twelve appearances of a reflection color
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-four-reflection-gaps]
created: 2026-11-28
---

## Goal
Exclude identity squares for cyclically reduced odd reflection words
with twelve appearances of a chosen color and nine odd gaps.
Allow arbitrary lengths for all gaps.

## Context
Three interior powers distribute among twelve dihedral arc shapes.
An exact residue and derivative replay leaves two residual shapes.
One closes with a second field calculation in reduced affine families,
and the other with degree-three rational row-span certificates.
[Proof and exact replay](../notes/fold-twelve-appearance-nine-gaps.md)

## Done when
- Verify the complete shape enumeration and the order-seven field
  and derivative checks, including all zero-residue interiors.
- Verify the inverse-paired tail argument on the affine profiles.
- Reproduce the order-eleven check for the reduced affine families
  and the cubic interior-product certificates for the last profiles.
- Record what is proved by the paper reduction and exact arithmetic,
  and the separate seven-gap scope at twelve appearances.

## Outcome
All nine-gap cases at twelve appearances are excluded. The paper
reduction covers the twelve dihedral arc shapes and excludes
inverse-paired tails by the determinant-one plane argument.

The external C++ and Python replay checked 23,727,920,916 order-seven
profiles, 611,586 affine first-derivative systems, and 465
second-derivative systems. Sixteen profiles passed those checks.
The three affine families of one shape were closed by a reduced
order-eleven screen and its derivative replay. The other thirteen
profiles were closed by exact cubic interior-product certificates.
The full replay and task lint passed.

The exclusions use paper deductions and exact external arithmetic.
The seven-gap cases at twelve appearances are separate.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
