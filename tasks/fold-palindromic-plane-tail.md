---
id: fold-palindromic-plane-tail
title: Formalize the determinant-one plane obstruction for involutive tails
status: claimed
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-sfj-20261128-burau4-r7m
depends: [fold-half-turn-trace]
created: 2026-11-28
---

## Goal
Verify in Lean that a determinant-one plane isometry followed by
an involutive tail can have involutive product only if the plane
factor is identity, provided the tail moves the fixed coordinate
to a nonisotropic plane projection.

## Context
This matrix argument removes palindromic profiles created by the
seven- and eight-gap reflection reductions. A first-column
specialization detects the nonisotropic plane projection for any
positive number of single-reflection turns.
[Lean lemmas](../Proofs/PalindromicPlane.lean)

## Done when
- Check the determinant-one plane calculation with a ring involution.
- Check the exact specialized first column and the nonzero plane norm
  for every positive integer number of turns.
- Audit the public theorems with the pinned kernel.

## Outcome
Lean verifies the plane obstruction in a commutative domain and the
integer specialization formula for every tail length. The targeted
kernel check and all three axiom audits passed with only the allowed
axioms. These lemmas cover the plane argument and its specialization
in the reflection exclusions. The arc normal forms and exact affine
searches are separate mathematical inputs.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-29 05:59 UTC codex-sfj-20261128-burau4-r7m: claimed
