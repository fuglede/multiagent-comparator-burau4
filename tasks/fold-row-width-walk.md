---
id: fold-row-width-walk
title: Search complete Laurent row walks of bounded width
status: open
area: python
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-projective-row]
created: 2026-11-29
---

## Goal
Search long folding words via the exact projective rows
reachable along paths of bounded Laurent width.

## Context
The projective-row criterion turns a collision between two
different peripheral cosets into an integral kernel witness.
An exact width bound gives finite components of the row graph.
[Coordinates and results](../notes/fold-row-width-walk.md)

## Done when
- Reproduce the normalized generator actions in the original frame.
- Verify a completed bounded-width component with exact arithmetic.
- Replay any nonperipheral collision in the original Artin convention.

## Outcome
The exact walk exhausted the width-6, width-8, and width-10
components with 3,416, 54,792, and 955,932 states. Width 12
then exhausted 17,615,788 states and reached a 610-letter
representative. No collision occurred. The separate exact
Python replay reproduced the first two components and checked
all four Artin-frame intertwiners and the two identities for a
substitution producing long narrow walks.
Width 13 exhausted a further 76,689,860 states and reached
a 987-letter representative with no collision. The compact
index also reproduced the exact width-10 census.

The branch implementation reused the smaller component and
reproduced the width-eight and width-twelve results. It
then completed width 14, checking 336,213,500 states and
reaching a 1,597-letter representative without a collision.
The largest of the 1,911,864 outside branches had 97,789
states.

The same implementation exhausted width 15, with
1,482,652,428 states and no collision. The longest
representative has 2,584 letters. The width-11 base
has 4,081,284 states and the largest of the 8,162,568
outside branches has 213,247 states.

Width 16 exhausted 6,571,625,796 states with no collision.
It reached a 4,181-letter representative and checked
35,231,576 outside branches from the width-12 base.
The largest branch had 487,110 states. The restartable
branch walk reproduces the entire width-10 census when
starting empty or from a checkpoint with missing batches.

Width 17 exhausted 29,259,882,420 exact states without a
collision and reached a 6,765-letter representative. It used
153,379,720 branches from width 13, the largest with 1,089,432
states. Summing all 74,893 checkpoint batches reproduces the
total and the branch count.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
