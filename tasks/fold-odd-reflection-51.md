---
id: fold-odd-reflection-51
title: Test odd reflection squares at cyclic length 51
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-49, fold-half-turn-moments]
created: 2026-11-29
---

## Goal
Continue the integral reflection-square search at cyclic length 51.

## Context
Use the preceding suffix-table sweep and the Lean-checked first and
third centered height conditions.
[Length 51 settings and replay](../notes/fold-odd-reflection-51.md)

## Done when
- Compare the moment screen with a direct independent computation.
- Complete all depth-fourteen shards and reproduce the Burnside total.
- Replay each survivor exactly in Laurent and original Artin coordinates.

## Outcome
All 16,384 shards covered 7,358,822,923,111 canonical words.
One word passed the two centered moments and the finite-field
trace. Its integral Laurent trace has 40 terms, and the original
Artin matrix of its square differs from the identity. The
indexed method matched the full length-31 run in both fields
and selected length-51 shards. This is an exact external computation.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
