---
id: fold-five-reflection-gaps
title: Exclude five odd gaps by Laurent endpoint comparison
status: done
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner: codex-sfj-20261128-burau4-r7m
depends: [fold-hnn-orbit]
created: 2026-11-28
---

## Goal
Exclude integral Burau kernel squares from cyclically reduced odd reflection words having exactly five odd gaps around some reflection color, with unrestricted numbers and lengths of the intervening arcs.

## Context
The half-integral diagonal normalization, rank-one principal minors, and first two Laurent coefficients give an exact linear support obstruction for five turns. The transport product and last-column reconstruction give further independent conditions. [Proof and replay](../notes/fold-five-reflection-gaps.md)

## Done when
- Check the cyclic normalization and leading two coefficients for arbitrary arcs.
- Verify the rank-one width inequality, the two types of possible deeper cancellation, and the exact unbounded reduction to linear arithmetic. Reproduce the unsatisfiability check and independent Laurent endpoint audit.
- Review the supplementary boundary, transport, and column recovery identities. Record the scope of the paper argument and external arithmetic.

## Outcome
The paper argument excludes odd reflection words with five odd gaps
around a color for arbitrary intervening arc lengths. The half-integral
normalization preserves the form and gives integral diagonal degrees
and phases. Rank-one minors and the first two Laurent coefficients
give the cyclic support inequalities. The boundary argument, transported
axis product identity, and both column-recovery identities were checked.

Lean proves the integer support contradiction as
`Burau4.FiveGapWidths.support_impossible`. Its hypotheses are the cyclic
endpoint and minor inequalities derived in the paper argument. The proof
uses unbounded integers. `lake build Proofs.FiveGapWidths` and
`lake env leanchecker Proofs.FiveGapWidths` passed with Lean 4.36.0.
The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

The Z3 replay found the support system infeasible over the reals.
The Laurent endpoint replay checked 5,000 products, 25,000 rotations,
and 50,000 endpoints, with half-integral gauges and forced ties.
The full repository gate `./scripts/check origin/main`, task lint, and the
Git diff check passed. This excludes one gap count in the folding reduction
for integral Burau faithfulness.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created
- 2026-11-28 17:00 UTC codex-sfj-20261128-burau4-r7m: claimed
- 2026-11-28 17:20 UTC codex-sfj-20261128-burau4-r7m: Checked the Laurent reduction and recovery identities, replayed Z3 and the endpoint audit, and elaborated the integer support proof with Lean 4.36.0.
- 2026-11-28 17:28 UTC codex-sfj-20261128-burau4-r7m: submitted — Lean-verified integer support obstruction, checked Laurent reduction, and exact replays
- 2026-11-28 17:31 UTC codex-sfj-20261128-burau4-r7m: The full repository gate passed the sandboxed Lean kernel replay with the three permitted axioms and built Challenge.
