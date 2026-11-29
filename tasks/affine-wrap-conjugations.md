---
id: affine-wrap-conjugations
title: Test finite-type substitutions in the affine kernel example
status: open
area: python
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: []
created: 2026-11-28
---

## Goal
Replace the affine wrap generator by conjugates of the middle half twist and check the resulting four-strand braids.

## Context
[Affine formula, finite-type tests, and replay](../notes/affine-wrap-conjugations.md)

## Done when
- Verify the affine Laurent identity for the seed commutator.
- Enumerate free folding conjugators through length eighteen in the
  four cyclic rotations of the affine labels.
- Reduce every field hit in the four-strand braid group.

## Outcome
The exact Laurent replay confirms the affine seed matrix. The two
finite-field tests cover 774,840,977 reduced folding conjugators
and all four cyclic rotations. The exact free folding calculation
shows that all 157,460 field hits are trivial braids. Calibration
matches sixteen direct Artin products and 212 direct field tests.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
