---
id: fold-reflection-gaussian-join
title: Index the normalized fourth-root translation test
status: open
area: python
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-block-index]
created: 2026-11-28
---

## Goal
Use the necessary Gaussian translation condition in the packed
reflection suffix join and check the full specialized square.

## Context
At the fourth root, the projection of the two affine translations
can be joined independently. The packed key uses their residues
modulo two. [Derivation and checks](../notes/fold-reflection-gaussian-join.md)

## Done when
- Prove the split projection for both final-height parities.
- Preserve exact shard coverage while adding the Gaussian filter.
- Compare positive and negative candidate subsets with direct
  Gaussian matrix multiplication in both calibration fields.

## Outcome
Width-22 counts and candidates agree with direct recursion and with
the split height ranges. An independent positive fixture checks ten
candidates that should pass the indexed join. The width-28 shard
contains 14,119,758 words in each field. Direct Gaussian multiplication
and the indexed join both retain 84 of its 176 earlier candidates.
The first 128 length-61 cutoff-height-one shards contain
31,942,967,893,632 words and give zero field survivors.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
