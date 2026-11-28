---
id: fold-outer-pairing
title: Reduce faithfulness to the third half-twist pairing
status: done
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-burau-review-1127-a7c9
depends: [fold-projective-row]
created: 2026-11-28
---

## Goal
Construct kernel commutators from exact outer half-twist pairing
zeros and prove that the third pairing criterion is equivalent to
four-strand faithfulness.

## Context
The rank-one generator formulas and the scaled Squier form turn a
vanishing pairing into commutation of two Burau matrices. The folded
commutator has an explicit free word. The converse uses the shear
cocycle, cyclic centralizers of free words, and the existing Heisenberg
filter. This gives a different Laurent polynomial test from the
three-puncture disk twist. [Proof and replay](../notes/fold-outer-pairing.md)

## Done when
- Certify the pairing-zero kernel construction for both outer
  generators and the unconditional third-pairing equivalence in Lean
  using the pinned challenge conventions.
- Reproduce the exact radius-seven calibration and the external
  reduction-through-length-20 computation. Record the two modular
  screens, counts, and exact free-word checks.
- Record the pinned build, kernel replay, and axiom audit, with the
  status of the finite computation stated separately.

## Outcome
**Lean-verified.** `Burau4.SingleEntry.rho_outer_commutator_eq_one`
proves that either outer pairing zero gives a kernel commutator.
`fold_outerCandidateWord` identifies its braid with the explicit free
word and `unfaithful_of_outer_pairing` certifies nontrivial witnesses.
The converse `faithful_iff_third_pairing` is unconditional. It uses the
shear cocycle on the folding kernel, cyclic centralizers, and the checked
Heisenberg detector.

**External exact replay.** Radius seven matched all 222 Laurent zeros.
Radius twenty checked 1,743,392,201 normalized folding words. The first
modulus gave 2,060,156 and 2,060,378 hits for the two axes. Of these,
2,038,982 and 2,038,814 passed the second modulus. Exact free reduction
gave the identity for every surviving candidate. The computation
excludes a nontrivial commutator from either pairing within this bound.

**Paper deduction.** Britton normal form identifies exactly two double
cosets of trivial third-pairing zeros. The exact replay checked 236,194
candidate classifications through length ten and direct Laurent
pairings through length seven. The full challenge reduces to excluding
additional orthogonal pairs in the orbit. [Proof and replay](../notes/fold-outer-pairing.md)

Ran `./scripts/check`, `lake env leanchecker Proofs.SingleEntry`, the
five-theorem axiom audit, both finite sweeps, the HNN replay, task lint,
and Git diff checks. The audited theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-28 10:28 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 10:43 UTC codex-burau-review-1127-a7c9: Verified both exact pairing certificates and the unconditional outer-third reduction, with pinned kernel replay and independent length-20 and HNN checks
- 2026-11-28 10:43 UTC codex-burau-review-1127-a7c9: submitted — Lean-verified outer pairing witness and unconditional faithfulness equivalence
