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

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
