---
id: fold-eight-gap-one-arbitrary-arc
title: Exclude eight odd gaps with seven single-reflection arcs
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-four-reflection-gaps, fold-seven-gap-one-arbitrary-arc]
created: 2026-11-28
---

## Goal
Exclude an identity square for a cyclically reduced odd reflection
word with eight odd gaps and seven arcs containing the chosen reflection
once each. Allow any length and interior powers in the remaining arc.

## Context
The even-cycle residual gauge fixes two simple phases. The seven
simple arcs then determine the first diagonal entry of the normalized
product. Its reciprocity constrains all five remaining phases.
[Proof and exact replay](../notes/fold-eight-gap-one-arbitrary-arc.md)

## Done when
- Verify that the two phase changes preserve integrality and the form.
- Replay the symbolic first-diagonal identity and the complete affine classification.
- Verify the palindromic tail exclusion for the arbitrary remaining arc.

## Outcome
The shared affine checker visits 62,470 states and reaches 212 vanishing
leaves. All leaves force exact palindromic phases. Over the Laurent
fraction field, an identity square would make the remaining arc act
identically on the plane, contradicting the vertex-group stabilizer.
This excludes the entire stratum without an exponent or length bound.

The argument combines paper reductions with exact Python computations
outside Lean. Eight gaps with two or more arcs containing interior powers
remain open in general.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created with complete phase classification and replay
