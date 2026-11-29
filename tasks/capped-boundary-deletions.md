---
id: capped-boundary-deletions
title: Reduce to kernel words trivial under all four peripheral deletions
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [capped-boundary-push]
created: 2026-11-28
---

## Goal
Use normality to impose the four peripheral deletions on the
capped boundary push reduction. Classify short unrestricted-power
patterns satisfying the deletion conditions.

## Context
Each deletion kernel has two noncommuting words, and a free
group is commutative-transitive on nontrivial elements.
[Reduction and replays](../notes/capped-boundary-deletions.md)

## Done when
- Check the normal-intersection reduction in Lean.
- Implement exact deletion checks on affine exponent families.
- Report what the short patterns and rank computations exclude.

## Outcome
Lean verifies that a nontrivial integral kernel contains a
nontrivial element killed by the four peripheral deletions.
The independent kernel checker passed. Both audited theorems
use only the permitted axioms. The first three deletions give
no candidate lattices through twelve syllables. The remaining
six lattices at thirteen through fifteen syllables are excluded
by rank and cubic arguments valid for all signed powers. The
replay matches 2,401 first-three-deletion cases and 97 fourth-
deletion matrix cases directly. The rank exclusions are paper
proofs. The exact jet replay excludes all 15 lattices at sixteen
syllables, 16 at seventeen, 68 at eighteen, 119 at nineteen,
372 at twenty, 712 at twenty-one, and 2,144 at twenty-two.
At twenty-two there are 16,409 templates. Nine lattices
survive fifth order. The sixth-order fourth deletion
excludes two and the sixth Laurent coefficient excludes
the other seven. These calculations retain the actual
signed exponent scale. Longer words remain open.

The circulation construction gives integral bases for the first
three deletions. Its native replay agrees with the old solver
through sixteen syllables and gives 5,027 spaces on 30,724
twenty-three-syllable templates. The two additional spaces at
twenty-two syllables are contained in spaces already tested.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
