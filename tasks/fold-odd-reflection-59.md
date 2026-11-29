---
id: fold-odd-reflection-59
title: Test odd reflection squares at cyclic length 59
status: open
area: python
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-57]
created: 2026-11-29
---

## Goal
Search the odd reflection words at cyclic length 59 for an
integral trace-one witness.

## Context
The centered height moments and two Taylor conditions at one
remain necessary at length 59. The suffix index now looks up
the cubic and pair keys within a single linear-moment range.
[Index and pilot](../notes/fold-odd-reflection-59.md)

## Done when
- Calibrate signed linear subranges against direct recursion.
- Match the independent count across the depth-seventeen shards.
- Replay each surviving word in Laurent and original Artin coordinates.

## Outcome
The exact-index calibration matched four direct shards in both
fields at widths 22 and 24. The first 16 length-59 shards covered
11,342,151,511,543 canonical words and emitted no survivors.
At the archived 5,008-shard checkpoint, coverage reached
1,453,968,637,324,791 canonical words (89.2871%). Exact Laurent and
original Artin replay excluded all twenty field survivors.
Full coverage remains in progress.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
