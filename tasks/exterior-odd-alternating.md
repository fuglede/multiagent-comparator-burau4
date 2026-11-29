---
id: exterior-odd-alternating
title: Detect alternating adjacent positive magnitudes in odd-run words
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-unit-trace]
created: 2026-11-29
---

## Goal
Find a uniform test when all positive magnitudes alternate
between two adjacent values and the lowest trace term cancels.

## Context
[Alternating adjacent magnitude proof](../notes/exterior-odd-alternating.md)

## Done when
- Compute the second coefficients that survive the tie.
- Give a common leading plane and a cyclic detection criterion.
- Replay both uniform cases and a mixed case exactly.

## Outcome
The paper proof normalizes each higher-lower pair using the
same change of coordinates. Its leading map surjects onto a
fixed plane. On that plane the higher interval's run length
determines a rotation or a rank-one map. This detects products
of arbitrary length with arbitrary lower intervals and uniform
higher-interval type. In the mixed case a cut at a rank-one
factor can avoid a vanishing transfer on both sides of it.

Lean verifies the leading plane and transfer identities. The
exact Laurent replay checks the pair coefficients, the cyclic
cut, and the example with vanishing leading matrices at every
pair boundary.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
