---
id: fold-odd-reflection-53
title: Test odd reflection squares at cyclic length 53
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-51]
created: 2026-11-29
---

## Goal
Continue the integral odd reflection-square search at cyclic length 53.

## Context
Use the indexed moment screen from length 51 with a larger suffix.
[Length 53 settings and verification](../notes/fold-odd-reflection-53.md)

## Done when
- Calibrate the wider index against direct complete enumerations.
- Cover all depth-fifteen shards and reproduce the Burnside total.
- Check every survivor by Laurent trace and original Artin multiplication.

## Outcome
The wider index matched full length-35 enumerations in both fields.
The corrected run completed 32,768 shards and matched the independent
count of 28,324,525,958,305. All seven modular survivors failed exact
Laurent and original Artin replay. The counting repair was also checked
against complete indexed and unindexed outputs on four affected shards.
This is an exact bounded computation for the kernel search.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
