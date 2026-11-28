---
id: fold-thirteen-appearance-eight-gaps
title: Exclude eight odd gaps with thirteen appearances of a reflection color
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-thirteen-appearance-ten-gaps]
created: 2026-11-28
---

## Goal
Exclude identity squares for cyclically reduced odd reflection words
with thirteen appearances of a chosen color and eight odd gaps.
All five interior powers and six free exterior phases remain unbounded.

## Context
This is the remaining eight-gap case after the ten- and twelve-gap
checks at thirteen appearances. The same even normalization and
cyclic derivative equations apply to 57 dihedral arc shapes.
[Proof and exact replay](../notes/fold-thirteen-appearance-eight-gaps.md)

## Done when
- Verify the even normalization and the 57-shape coverage.
- Reproduce the complete field screen, inverse-paired tail criterion,
  and derivative exclusions through order three.
- Preserve the default and ten-gap replay modes and distinguish the
  paper argument from the exact external arithmetic in Outcome.

## Outcome
All eight-gap cases at thirteen appearances are excluded. The replay
checked 2,783,203,125 residue tuples, of which 1,538,743 had trace
one and identity square in the field. There are 7,036 profiles after
the first derivative, 141 after the direct second check, and 63 after
quadratic affine saturation. The cubic checks exclude all 63 by a
forced zero among one, two or three known nonzero interiors, in
20, 29 and 14 cases respectively.

This is a paper reduction supported by exact C++ and Python
arithmetic. The eight-, ten- and twelve-gap replay modes passed,
along with task lint.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
