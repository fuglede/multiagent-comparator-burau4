---
id: fold-odd-reflection-61
title: Test odd reflection squares at cyclic length 61
status: open
area: python
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-59]
created: 2026-11-29
---

## Goal
Use sixth-root derivatives to screen odd reflection words of
cyclic length 61 for an integral trace-one witness.

## Context
Four Nielsen-related height-residue tests are equivalent to the
full first derivative of an odd reflection square at a primitive
sixth root when the square specializes to identity.
[Proof and indexed implementation](../notes/fold-odd-reflection-61.md)

## Done when
- Check the derivative conditions and calibrate indexed output.
- Match independent full coverage and replay all survivors exactly.

## Outcome
The four necessary tests follow from the paper derivative
calculation. Exact Laurent replay checks 1,023 diagonal and 291
full derivatives. The length-39 calibration shard has eight
survivors after the four tests, compared with 79 before them.
The width-22 height partitions reproduce direct counts and
candidate sets, and the width-26 fixed-height shard agrees
on 2,634,654 words in both fields.
The length-61 pilot covers 10,838,009,345,605 words on the
first eight prefix shards at cutoff heights from minus two
through two. No word survived. Full coverage is pending.

Six-byte records retain the same exact full-cubic test.
Both width-22 and width-26 calibrations passed after this
change.
The first 32 prefix shards at cutoff heights minus five through
five covered 74,407,088,158,959 canonical words and emitted no
survivors. The narrower pilot falls within this prefix and height
range. Full coverage remains pending.


## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: added sixth-root derivative tests
