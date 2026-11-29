---
id: fold-odd-reflection-55
title: Test odd reflection squares at cyclic length 55
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-53]
created: 2026-11-29
---

## Goal
Continue the exact odd reflection-square search at cyclic length 55.

## Context
Use the centered moments and a shared in-memory suffix index.
[Length 55 settings and verification](../notes/fold-odd-reflection-55.md)

## Done when
- Calibrate the shared index and interrupted-run recovery.
- Complete every depth-sixteen shard and match Burnside's count.
- Replay the survivors exactly in Laurent and original Artin coordinates.

## Outcome
The shared index, the two-field check, and the small resume test
passed calibration. The run restarted with the widened counting
buffer after an independent correction of the first 235 shards.
It completed all 65,536 shards and matched Burnside's total of
109,178,172,784,765. All 50 survivors failed the exact Laurent
and original Artin replay. This is a bounded exact computation.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
