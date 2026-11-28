---
id: fold-seven-gap-one-arbitrary-arc
title: Exclude seven odd gaps with six single-reflection arcs
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-three-reflection-gaps, fold-half-turn-trace]
created: 2026-11-28
---

## Goal
Exclude an identity square for a cyclically reduced odd reflection
word with seven odd gaps around a chosen color and six arcs that
contain that color only once. Allow arbitrary arc lengths and powers.

## Context
The six simple arcs determine the first row of the normalized product
independently of the remaining arc. Reciprocity and rank-one divisibility
constrain that row. A palindromic tail also allows the plane stabilizer
argument. [Proof and exact replay](../notes/fold-seven-gap-one-arbitrary-arc.md)

## Done when
- Verify the integral normalization and the first-row formula.
- Reproduce complete affine reciprocity classification for the unbounded phases.
- Reproduce the exceptional Laurent remainders and verify the palindromic case.

## Outcome
The affine search reaches 114 vanishing leaves in 5,930 states. Its
integer solutions are palindromic phases and eight explicit phase tuples.
The eight exceptions fail Laurent rank-one divisibility. In the palindromic
case an identity square would force the arbitrary arc to act identically
on the plane, contrary to the plane stabilizer. This excludes the whole
stratum without a bound on the number or size of its interior powers.

The proof combines paper arguments with a passing exact Python replay
outside Lean. The seven-gap case with multiple arcs containing interior
powers remains open in general.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created with exact exclusion and replay
