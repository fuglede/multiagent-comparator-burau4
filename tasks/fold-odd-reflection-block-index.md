---
id: fold-odd-reflection-block-index
title: Reduce suffix memory and calibrate a width-28 reflection join
status: open
area: python
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-61]
created: 2026-11-29
---

## Goal
Increase suffix width while preserving the complete indexed
moment and residue joins.

## Context
The modular matrix and exact moment totals of a suffix are
reconstructed from two short blocks.
[Index design and reproduction](../notes/fold-odd-reflection-block-index.md)

## Done when
- Match the earlier width-22 partition and direct calibrations.
- Verify a width-28 shard and record coverage at length 61.

## Outcome
Width 22 matches the direct count and all candidates from four
shards at length 43 in both fields. At width 28 the fixed-height
length-55 shard contains 14,119,758 words and gives identical
field survivor sets to direct recursion. The width-28 calibration
uses approximately 2.3 GiB peak resident memory. The width-28
length-61 pilot covered 33,243,161,465,236 canonical words
at cutoff height zero across 128 prefix shards. There were no
field survivors. [Exact shard counts](../notes/fold-odd-reflection-sweep/length61-height-zero-width28.tsv)

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
