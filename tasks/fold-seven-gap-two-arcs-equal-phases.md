---
id: fold-seven-gap-two-arcs-equal-phases
title: Exclude two arbitrary arcs with equal simple phases at seven gaps
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-five-reflection-gaps, fold-half-turn-trace, fold-three-reflection-gaps]
created: 2026-11-28
---

## Goal
Exclude identity squares at seven odd gaps with two arbitrary arcs
and five single-reflection arcs whose normalized phases are equal.
Treat all distributions of the five simple arcs and arbitrary lengths
and powers in the other two arcs.

## Context
The two connector matrices fix a product of first coordinates of
the negative axis. When the simple phases coincide, cyclotomic
factorizations give finite possibilities for these coordinates. A
specialization of the connector diagonal forces an exact remaining
axis coordinate. [Proof and controls](../notes/fold-seven-gap-two-arcs-equal-phases.md)

## Done when
- Verify the overlap and the norm factorizations for all three connector splits.
- Verify the specialization that fixes the axis for each parity.
- Reproduce the exact Laurent controls and verify the vertex-group recovery of both arcs.

## Outcome
The three splits of the five equal simple arcs reduce to six axis
possibilities, one for each split and parity. The specialization
and exact-vector stabilizer force the two unknown arcs to be a
trivial arc and a single reflection. This rules out the full
stated stratum with no interior length or exponent bound.

The result is a paper proof backed by passing exact Python controls
outside Lean. Unequal simple phases remain open in general.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created with three-split proof and exact replay
