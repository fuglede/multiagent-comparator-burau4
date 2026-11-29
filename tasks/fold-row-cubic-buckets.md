---
id: fold-row-cubic-buckets
title: Split oversized projective row groups by cubic grid sums
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-row-exponent-buckets]
created: 2026-11-29
---

## Goal
Extend exhaustive row comparisons to half-radius 23 by dividing
the largest exponent groups without losing any projective pair.

## Context
A polynomial first derivative in the normalized frame and a
disk-twist-preserving change of basis give two necessary signed
grid-sum equalities.
[Derivation, implementation, and replay](../notes/fold-row-cubic-buckets.md)

## Done when
- Verify the moment conditions and the subgroup counts.
- Reproduce the complete radius-23 count and replay all survivors.

## Outcome
The paper derivation gives two exact integer invariants of a
projective collision. Replays checked 512 Artin derivatives,
the 179 existing exact calibration pairs at radius six, and all
104,976 canonical rows at radius ten. Forward and backward
counts agreed in both complete calibrations. An independent
radius-23 count gives 167,365,651,248 rows and shows that the
largest refined group has 103,040,890 rows. The full run is in
progress.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
