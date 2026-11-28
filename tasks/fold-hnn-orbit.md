---
id: fold-hnn-orbit
title: Certify the Bass–Serre orbit reduction
status: claimed
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner: codex-burau-review-1127-a7c9
depends: [fold-single-entry]
created: 2026-11-28
---

## Goal
Prove faithfulness on the single-entry stabilizer and reduce the folding representation's faithfulness to absence of cycles in its Laurent orbit graph.

## Context
The checked single-entry criterion identifies the fixed subgroup
$H=\langle a,b^{-1}ab\rangle$ for the first shear. Its quotient
action transverse to the first Burau line has an explicit
two-generator projective ping-pong proof. The presentation
$F=\langle a,c,b\mid bcb^{-1}=a\rangle$ gives a locally
injective equivariant map from the Bass–Serre tree to the
Laurent orbit graph. The norm identity restricts every edge
plane to its two endpoints. Orthogonality at $t=i$ and
over the fraction field rules out odd cycles and cycles
through length four. [Paper proof and exact replay](../notes/fold-hnn-orbit.md)

## Done when
- Verify the transverse quotient and four disjoint ping-pong
  sectors and prove that the integral folding representation is
  injective on $H$.
- Formalize the graph of translates of the first Burau line and
  the Bass–Serre map. Prove local injectivity, the integral
  edge-plane condition, and the conditional implication from
  acyclicity to folding faithfulness. Certify the stable-letter
  lower bound from absence of odd and four-edge cycles.
- Check the eigenbasis transition formulas, the exact
  two-place cancellation and bandwidth examples, and the
  local-field hexagon showing that residual anisotropy alone is
  insufficient. Record the pinned Lean and exact arithmetic checks.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
- 2026-11-28 10:23 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 10:39 UTC codex-burau-review-1127-a7c9: Verified the HNN normal form, faithful 2-adic vertex specialization, and integral two-axis rigidity with pinned Lean and kernel replays
