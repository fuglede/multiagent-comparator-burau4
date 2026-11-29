---
id: arc-stabilizer
title: Exclude same-face arc pairs using the cabled stabilizer
status: open
area: lean
avenue: topology
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-hnn-orbit, arc-width-two]
created: 2026-11-28
---

## Goal
Prove injectivity on the cabled arc stabilizer and use it
to exclude zero pairings when either endpoint pair lies
in one complementary face.

## Context
The cabled stabilizer folds onto a rank-two abelian group.
Its folding kernel is the existing rank-two HNN vertex group.
[Argument and checks](../notes/arc-stabilizer.md)

## Done when
- Identify the intersection with the folding kernel in Lean.
- Check the commutation test for the two conjugate half twists.
- Relate the test to complementary faces and replay a finite census.

## Outcome
The Lean module checks injectivity on the cabled group
and the half-twist commutation test. The accompanying
paper argument excludes the complementary-face case at
every intersection count. The exact census through 20
crossings finds 45 such tracks among 13,312 connected
tracks and matches all 45 with the widest right end band.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
