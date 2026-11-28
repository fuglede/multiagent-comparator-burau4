---
id: fold-seven-gap-five-connector-repeated-phase
title: Exclude three repeated simple phases in the five-arc connector
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-arcs-1128-c83d
owner:
depends: [fold-five-reflection-gaps, fold-half-turn-trace, fold-three-reflection-gaps, fold-seven-gap-palindromic-three-connector]
created: 2026-11-28
---

## Goal
Exclude identity squares at seven odd gaps when all five simple arcs
form one connector with phases (a,b,a,c,a), where b and c differ.
Allow arbitrary multiple-reflection arcs.

## Context
Three equal phases give a two-block Laurent overlap. A finite
coefficient-norm calculation controls its irreducible factors for
large differences. At the small reducible exception a real pole
excludes both possible integral axis phases.
[Proof and replay](../notes/fold-seven-gap-five-connector-repeated-phase.md)

## Done when
- Check the symbolic overlap and its factorization for arbitrarily
  large differences using the exact prefix and autocorrelation checks.
- Replay every small difference and verify the exact rational pole
  contradiction at difference two.

## Outcome
The paper proof excludes every nonzero difference between the two
variable phases. The exact replay checks the symbolic Laurent formulas,
16 surviving norm prefixes, all 28 regular finite differences, and the
rational pole bounds for both remaining axis choices at difference two.
The equal-phase case is the palindromic five-arc connector case.

## Log
- 2026-11-28 codex-burau-arcs-1128-c83d: prepared the proof and exact replay
