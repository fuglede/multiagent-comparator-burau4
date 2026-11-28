---
id: fold-odd-reflection-43
title: Test odd reflection squares at cyclic length 43
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-sweep]
created: 2026-11-28
---

## Goal

Continue the integral kernel search at cyclic length 43 and make the
longer necklace sweeps resumable by binary prefix.

## Context

The preceding sweep provides the reduction to binary necklaces, the
modular trace sieve and the exact Artin matrix replay.
[Length 43 results and commands](../notes/fold-odd-reflection-43.md)

## Done when

- Reproduce the depth-ten prefix partition and the independent total.
- Verify the modular residue, Laurent trace and decoded Artin matrix
  for every survivor.
- Check restart from an incomplete prefix directory.

## Outcome

The 1,024 prefixes covered 34,093,383,807 canonical words, matching
the Burnside count. All 36 modular survivors were checked over the
Laurent ring and by exact multiplication in the original Artin
frame. Every square had a nonidentity image. The small calibration
and interrupted length-nine replay both passed. These are exact
external computations. The length-45 sweep is the next bound.

## Log

- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
- 2026-11-28 codex-sfj-20261128-burau4-r7m: verified all length-43 shards and exact survivors
