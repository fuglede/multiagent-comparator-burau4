---
id: fold-eight-reflection-appearances
title: Exclude eight appearances of a reflection color
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-three-reflection-gaps, fold-five-reflection-gaps, fold-half-turn-trace]
created: 2026-11-28
---

## Goal
Exclude an identity square for every cyclically reduced odd
reflection word in which a chosen color appears exactly eight times,
without imposing a length bound.

## Context
The one-, three-, and five-gap exclusions leave seven odd gaps.
There is one even gap, which supplies the sole interior power of
the normalized turns. [Proof and replays](../notes/fold-eight-reflection-appearances.md)

## Done when
- Verify the half-integral frame change and the common shift to
  integral exterior phases.
- Reproduce the complete finite-field check for both unit exponents.
- Verify and replay the two unbounded support exclusions for larger
  interior exponents.

## Outcome
The order-eleven field replay checked all 3,543,122 phase tuples
for the two signs of a unit interior exponent and found zero
trace-one values. For each sign with magnitude at least two, the
exact linear integer support model returned unsatisfiable. Its
constraints include both directions of the transported norm-two
axis recurrence and allow arbitrary deeper coefficient cancellation.

The proof uses paper reductions, exact field enumeration, and
external exact arithmetic. It eliminates the eight-appearance
case and leaves seven gaps with larger color counts open.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
