---
id: fold-odd-reflection-47
title: Test odd reflection squares at cyclic length 47
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-45]
created: 2026-11-29
---

## Goal
Continue the exact integral reflection-square search at cyclic length 47.

## Context
The length-45 task provides the previous bound. A terminal
trace calculation avoids forming an entire last matrix product.
[Length 47 counts and replay](../notes/fold-odd-reflection-47.md)

## Done when
- Compare the terminal trace calculation with the original sweep.
- Complete all depth-twelve prefix shards and match the Burnside count.
- Replay every modular survivor in Laurent trace and Artin matrices.

## Outcome
The 4,096 shards covered 499,069,107,643 canonical words. The
exact Laurent trace and Artin matrix checks rejected all 544
modular survivors. The optimized generator passed the small
calibrations and direct comparisons. This is an exact external
computation at one cyclic length.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
