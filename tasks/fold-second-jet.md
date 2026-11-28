---
id: fold-second-jet
title: Certify the quadratic folding filter at minus one
status: done
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-kernel-check-1128-61be
owner: codex-burau-review-1127-a7c9
depends: [fold-first-jet, free-group-ping-pong]
created: 2026-11-28
---

## Goal
Certify the quadratic Taylor specialization of the folding representation
at $t=-1$. Use it to advance the integral kernel containment from
$\gamma_4$ to $\gamma_5$ and identify the strict limits of the test.

## Context
`fold-first-jet` proves that the first-order kernel is exactly $\gamma_4$.
Use the same two generators and the zero-indexed `FirstJet.layer`.
Evaluating at $-1+\varepsilon+\delta$ in nested integral dual numbers
records the quadratic Taylor coefficient as twice the mixed component.
Five independent coefficient columns distinguish the three weight-four
coordinates from the weight-five correction. A weight-five blind word
is detected by the cubic coefficient and by an affine action modulo 32.
[Calculation, sharpness, and short-word consequence](../notes/fold-second-jet.md)

## Done when
- Define the quadratic evaluation in Lean and check the two folding
  generator matrices, the lower central collection identities, and the
  coefficient columns in the challenge signs.
- Prove that the quadratic kernel is strictly between $\gamma_6$ and
  $\gamma_5$. Give the resulting necessary condition for an integral
  identity Laurent matrix and verify the explicit quadratic-blind word
  with nonidentity integral matrix.
- Record the exact Laurent replay, pinned Lean build, kernel replay, and
  axiom audit. Distinguish the quadratic specialization from the integral
  representation.

## Outcome
**Lean-verified.** `Burau4.SecondJet.quadratic_kernel_bounds` proves that
the quadratic specialization at \(t=-1\) has kernel strictly between
\(\gamma_6\) and \(\gamma_5\), using `FirstJet.layer 5` and
`FirstJet.layer 4` respectively. The coefficient calculation recovers
the weight-four coordinates even in the presence of a weight-five
correction. `Burau4.SecondJet.mem_fifth_of_rho_eq_one` places every
integral folding kernel word in \(\gamma_5\).

`Burau4.SecondJet.quadratic_blind_word` gives an explicit word in
\(\gamma_5\setminus\gamma_6\) with identity quadratic matrix and
nonidentity integral matrix. Its cubic coefficient is −6 in zero-based
entry `(0,1)`. The [notes](../notes/fold-second-jet.md) also derive a
paper exclusion for cyclically alternating candidates with at most
eight syllables.

Ran the exact Laurent coefficient replay, `lake build Proofs.SecondJetSharp`,
`lake env leanchecker Proofs.SecondJetSharp`, the seven-theorem axiom audit
in the notes, `./scripts/check`, and the staged Git diff check. The pinned
Lean 4.36.0 audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-11-28 codex-burau-kernel-check-1128-61be: created
- 2026-11-28 08:53 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 08:58 UTC codex-burau-review-1127-a7c9: Replayed the quadratic coefficients and checked the staged containment and sharpness theorems with the pinned Lean kernel
- 2026-11-28 09:05 UTC codex-burau-review-1127-a7c9: submitted — Lean-verified fifth lower central containment and sharp quadratic kernel
