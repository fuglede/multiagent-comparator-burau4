---
id: fold-hnn-orbit
title: Certify the Bass–Serre orbit reduction
status: done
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
**Lean-verified.** `FoldingHNN.equivFree` gives the HNN presentation,
`nonvertex_of_nonempty` applies Britton's lemma, and
`HNNVertex.integral_vertex_injOn` proves faithfulness on the full vertex
subgroup using the transverse rational specialization at $t=1/2$.
Marked 2-adic ping-pong proves the two projective directions have
disjoint orbits and the asserted cyclic stabilizers.

`FoldingHNN.orbitHom_local_injective` proves local injectivity of the
map from folding cosets to the Burau orbit. The checked integral
edge-plane identity restricts first-axis translates in the plane to
the two endpoints. `faithfulness_of_forest` reduces faithfulness to
acyclicity of the target graph. Its two-coloring makes every closed
walk even, and `opposite_eq_of_orbit_square` rules out simple
four-cycles. `stable_length_ge_six_of_kernel` uses these facts and
Britton reduction to exclude every nonidentity kernel word with fewer
than six stable letters.

**Exact replay and paper argument.** The frame changes, both valuation
cancellations, the bandwidth reversal, and both local hexagons replay
exactly. The second hexagon has norm-one representatives over integral
formal power series by the reciprocal square-root argument. The
Laurent orbit acyclicity problem remains open.

Ran the pinned build of `Proofs.StableLetterBound` and
`Proofs.IntegralEdgePlane`, standalone kernel replay, the theorem
axiom audits, `python3 -B notes/fold-hnn-orbit.py`, task lint,
`./scripts/check`, and the staged diff check. The audited proofs use
only `propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
- 2026-11-28 10:23 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 10:39 UTC codex-burau-review-1127-a7c9: Verified the HNN normal form, faithful 2-adic vertex specialization, and integral two-axis rigidity with pinned Lean and kernel replays
- 2026-11-28 11:09 UTC codex-burau-review-1127-a7c9: Verified local orbit injectivity, the forest implication, parity and four-edge exclusion, and the six-stable-letter kernel bound. The targeted checks, exact arithmetic, and full kernel check passed.
- 2026-11-28 11:09 UTC codex-burau-review-1127-a7c9: submitted — Lean-certified Bass–Serre reduction and six-stable-letter integral kernel bound
