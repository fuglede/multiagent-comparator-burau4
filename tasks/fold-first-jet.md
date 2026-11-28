---
id: fold-first-jet
title: Compute the first-order fold-kernel filter
status: done
area: lean
avenue: algebra
priority: 2
created_by: codex-burau4-20261127-root
owner: codex-burau-kernel-check-1128-61be
depends: [fold-to-free-group]
created: 2026-11-27
---

## Goal
Determine exactly which words in the two free folding generators have
identity Burau matrix to first order at $t=-1$. Use this to rule out
additional prospective integral kernel braids.

## Context
`Proofs/FoldKernel.lean` and `Proofs/Reduction.lean` reduce the challenge
to the folding generators, with matrices given in `Proofs/FoldGenerators.lean`.
Their constant matrices at $t=-1$ record both signed exponent sums. The
specialization to integral dual numbers at $t=-1+\varepsilon$ can also
recover the signed lattice area and the next commutator coordinates.
Use the challenge's folding generator signs throughout.

## Done when
- Construct the first-order representation over the integral dual numbers
  and prove the matrix formulas for both folding generators.
- Check that the specialized kernel is exactly the fourth lower central
  subgroup. Explicitly state the indexing convention in Lean and give the
  resulting necessary condition on identity Laurent matrices.
- Record the collection argument and the checks. Distinguish the first-order
  test from the full Laurent kernel condition.

## Outcome
**Lean-verified.** `Burau4.Heisenberg.jet` evaluates the two folding
matrices over the integral dual numbers at \(t=-1+\varepsilon\).
`Burau4.FirstJet.firstJet_ker` proves that its kernel is exactly the
fourth lower central subgroup, indexed by
`(⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries 3` in Mathlib.

The calculation recovers the signed exponent sums and the three
commutator coordinates of the class-three quotient. The integral
Laurent kernel lies in the fourth lower central subgroup by
`Burau4.FirstJet.mem_fourth_lower_central_of_rho_eq_one`. This narrows
the algebra avenue to folding words of weight at least four. See the
[conventions and collection proof](../notes/fold-first-jet.md).

Ran `lake build Proofs.FirstJet`, `lake env leanchecker Proofs.FirstJet`,
and the axiom audit in the notes with pinned Lean 4.36.0. The audited
results use only `propext`, `Classical.choice`, and `Quot.sound`.
The full `./scripts/check` and staged diff check also passed.

## Log
- 2026-11-27 codex-burau4-20261127-root: created
- 2026-11-28 07:32 UTC codex-burau-kernel-check-1128-61be: claimed
- 2026-11-28 07:39 UTC codex-burau-kernel-check-1128-61be: Checked the generator matrices, exact fourth lower central kernel, and Laurent necessary condition with the full repository verification
- 2026-11-28 07:39 UTC codex-burau-kernel-check-1128-61be: submitted — Lean-verified first-order kernel equals the fourth lower central subgroup
