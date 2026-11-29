---
id: fold-odd-reflection-49
title: Test odd reflection squares at cyclic length 49
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-47]
created: 2026-11-29
---

## Goal
Continue the integral reflection-square search at cyclic length 49.

## Context
The length-47 task provides the previous bound. A second calibrated
prime specialization reduces the number of exact replays.
[Length 49 settings and replay](../notes/fold-odd-reflection-49.md)

## Done when
- Calibrate the second finite-field instantiation against exact replays.
- Complete all depth-thirteen prefix shards and match the Burnside count.
- Replay every modular survivor in Laurent trace and original Artin matrices.

## Outcome
The 8,192 shards covered 1,914,795,759,939 canonical words, matching
Burnside's count. Laurent trace and original Artin matrix replay
rejected all 960 modular survivors. The optimized enumeration matched
the previous implementation on complete length-21 coverage at both
primes and on selected length-35 and length-49 shards. This is an
exact external computation.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
