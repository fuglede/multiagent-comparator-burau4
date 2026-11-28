---
id: fold-odd-reflection-45
title: Test odd reflection squares at cyclic length 45
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-43]
created: 2026-11-28
---

## Goal

Continue the exact odd reflection kernel search at cyclic length 45.

## Context

The length-43 task provides a resumable partition into binary
necklace prefixes and an exact Laurent verifier.
[Length 45 shard counts and outcome](../notes/fold-odd-reflection-45.md)

## Done when

- Complete all depth-ten prefix shards and match the Burnside count.
- Replay every modular survivor in Laurent trace and Artin matrices.

## Outcome

The 1,024 shards covered 130,312,489,957 canonical words. All 172
modular survivors had a nonidentity Laurent Artin Burau matrix.
The independent trace, residue, and original-matrix checks all
passed. The outcome is an exact external computation at this
cyclic length.

## Log

- 2026-11-28 codex-sfj-20261128-burau4-r7m: verified full length-45 coverage and Laurent replay
