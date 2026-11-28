---
id: fold-seven-gap-three-two-opposite-phases
title: Exclude opposite connector phase differences at seven gaps
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-seven-gap-three-two-unit-axis, fold-seven-gap-palindromic-three-connector]
created: 2026-11-28
---

## Goal
Exclude identity squares at seven odd gaps with two arbitrary arcs
and a three/two simple-arc split when the two connector phase differences
sum to zero. Allow all remaining phases and interior words to vary.

## Context
Opposite phase differences turn the overlap into a difference of
two shifted squares. Parity determines its factorization. The
local axis norm gives an obstruction even when both coordinates
are nonunits. [Proof and exact replay](../notes/fold-seven-gap-three-two-opposite-phases.md)

## Done when
- Verify both parity factorizations and the seventh factor's multiplicity.
- Reproduce the prefix certificates and all finite modular checks.
- Verify the seventh-factor and odd nonunit norm obstructions.

## Outcome
The coefficient prefix certificates at lengths eight and fifteen
cover the unbounded odd and even regimes. Modular factor degrees
settle 21 odd irreducible residual factors and ten even residuals.
The remaining odd factor is exactly the seventh cyclotomic polynomial.
The norm near minus one excludes the odd two-factor partitions,
and the seventh-root norm excludes a pure seventh coordinate for
both parities. Together with the unit-axis exclusion this covers
all opposite differences and arbitrary interior lengths.

The proof uses paper arguments and passing exact Python controls
outside Lean.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created with both parity proofs and exact replay
