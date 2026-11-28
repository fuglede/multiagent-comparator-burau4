---
id: fold-seven-gap-three-two-reciprocal-bound
title: Bound reciprocal-factor exceptions in the seven-gap three/two split
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-seven-gap-three-two-affine-exceptions]
created: 2026-11-28
---

## Goal
Give an explicit finite search bound for phase differences at which
the three/two overlap and its reciprocal have a common noncyclotomic
root.

## Context
The fixed common-zero curve has no component in a monomial relation.
A short monomial relation for any parameter specialization then
bounds the degree of a common root in terms of the phase size.
The trace functions give the complementary height upper bound.
[Proof and exact controls](../notes/fold-seven-gap-three-two-reciprocal-bound.md)

## Done when
- Verify the curve valuations and coordinate-function degrees.
- Verify the short relation and algebraic degree bound.
- Check the conversion to the stated explicit parameter bound.

## Outcome
Any common non-root-of-unity zero has phase differences of maximum
absolute value strictly less than \(2^{40}\). The proof gives an
explicit finite box for noncyclotomic reciprocal factors. It uses
Voutier's height bound and passing exact arithmetic controls outside
Lean. Enumeration of the box remains pending.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: proved the explicit bound and replayed its constants
