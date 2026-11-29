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
At length 61, the first 128 prefixes at cutoff heights one, minus one,
two, and minus two give zero field survivors in 31,942,967,893,632,
32,676,040,802,883, 29,024,591,747,370, and 30,403,916,566,360 words,
respectively. The height-zero slice covers 136,132,079,125,676 words
with no survivor on the first 640 prefixes. Height three adds
24,803,128,055,012 words with zero field hits. Height minus three
adds 26,691,926,122,649 words with one field hit, which fails the
exact Laurent identity. These disjoint runs cover 311,674,650,313,582
words with zero exact survivors.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
