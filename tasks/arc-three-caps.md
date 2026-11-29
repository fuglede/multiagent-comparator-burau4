---
id: arc-three-caps
title: Reduce the kernel problem to simultaneous cap choices
status: open
area: math
avenue: topology
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-axis-ribbons]
created: 2026-11-28
---

## Goal
Use the normal-subgroup structure of the five-marked sphere to combine the different Burau pairings on a shared-endpoint arc pair.

## Context
[Simultaneous cap reduction and weighted replay](../notes/arc-three-caps.md)

## Done when
- Show that a nontrivial integral kernel would give an arc pair compatible with every cap.
- Give the corresponding chord and winding constraints.
- Calibrate an exact search against an independent Artin computation.

## Outcome
The paper reduction restricts the open problem to tripod
ribbons with three simultaneous half-twist axis equalities.
For a pair arising from the common normal subgroup, the
arm-meridian word must become trivial after both endpoints
are filled. Two additional twisted pairings test the caps
at the shared endpoints. Direct weighted Artin multiplication
checks all five formulas on four rational models. The generic
normal-subgroup lemma passes the independent Lean kernel
checker and its exported proof uses only the permitted axioms.
A paper argument excludes the family with arm lengths
\((u,u,2u)\) and starts zero and one at every size. A second
argument excludes \((u,u,2ku)\) at start zero when \(2k+2\)
divides \(u\), together with its reflected and reversed
diagrams. The exact replay through 490 crossings covers
3,165,100,374 connected oriented diagrams and finds no
simultaneous Laurent match.
The 32 diagrams meeting both the capped slope and arm-word
conditions fail the derivative test.
The cabled stabilizer excludes a face incident to both
endpoints at every crossing count. The smaller companion
pair must have three monomial-shifted profiles with gaps
three, two, and two. The exact replay excludes those
profiles through 440 companion crossings.

The companion comparison now uses exact phases and both endpoint caps.
Twenty weighted Artin products calibrate the disjoint profiles.
Through 338 crossings, 16 oriented diagrams pass the five signed
value and derivative tests at minus one. Each fails the full Laurent
comparison, independently checked by the face-cycle calculation.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
