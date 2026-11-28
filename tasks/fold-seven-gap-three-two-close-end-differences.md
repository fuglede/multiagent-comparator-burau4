---
id: fold-seven-gap-three-two-close-end-differences
title: Exclude the remaining close end differences in the seven-gap three/two split
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-seven-gap-three-two-close-phase-sums]
created: 2026-11-28
---

## Goal
Exclude the seven-gap three/two split for \(8\le |r|\le134\), with
unrestricted short-connector phases and both arbitrary arc interiors.

## Context
The two shifted coefficient blocks for fixed end difference give
exact tail prefix tests. The close phase-sum certificate supplies
shared sparse convolution and finite-field subgroup replays.
[Proof and replay](../notes/fold-seven-gap-three-two-close-end-differences.md)

## Done when
- Exhaust or structurally exclude both unbounded tails at each end difference.
- Check reciprocal factors and the finite residual ranges exactly.

## Outcome
All cases with \(8\le |r|\le134\) are excluded. The exact prefix
checker resolves 173 tails, and the separated-block argument supplies
the other positive tails. Finite-field subgroup tests exclude one
irreducible reciprocal candidate per end difference. The occasional
simple \(\Phi_7\) is covered by the pure seventh-factor proof.

The exact replay checked 39,833 pairs, including 1,622 pure seventh
assignments and 148 other assignments with both coordinates nonunit.
All fail the stated tests. This is a paper proof with exact external
arithmetic. General reciprocal factors and the full challenge remain
open.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: exhausted all fixed-r tails and checked their finite residuals
