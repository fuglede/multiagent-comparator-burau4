---
id: arc-axis-ribbons
title: Reduce the arc-axis problem to path and tripod ribbon diagrams
status: open
area: math
avenue: topology
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-ribbon-models]
created: 2026-11-28
---

## Goal
Classify common-endpoint ribbon diagrams and search their exact half-twist pairings for a nontrivial integral witness.

## Context
[Arc-axis criterion, path and tripod matchings, and exact replay](../notes/arc-axis-ribbons.md)

## Done when
- Derive the scalar pairing condition for equal half-twist axes.
- Enumerate the common-endpoint ribbons by paths and tripods.
- Compare the grading with direct Artin matrices and report the
  crossing bound reached by the exact search.

## Outcome
The paper reduction expresses the challenge by arc axes with
common endpoints. Every minimal ribbon has a path or tripod
as its chord dual tree. The matching generator agrees with the
direct Dyck enumeration through twelve crossings. The replay
checks 214 explicit Artin products and exhausts 200,322 ribbon
placements through thirty-two crossings. The 7,226 placements
with zero capped pairing all fail the full Laurent condition
for equality of axes. A further paper argument excludes the
path families with reflection offsets \(\pm1\) and
\(\pm(m-1)\) at every crossing count, where \(m\) is the
number of chords. It uses the exact signed degree increments
along each reflection path.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
