---
id: fold-palindromic-plane-tail
title: Formalize the determinant-one plane obstruction for involutive tails
status: done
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
Lean verifies the determinant-one plane argument over a commutative
domain and its integer specialization for single-turn tails. The new
signed-height lemma applies to every odd tail spelling with signed
\(b\) exponent other than minus one, regardless of its length.
It converts the negative-unit first column to the Laurent plane
obstruction via anisotropy. This extends the plane calculation used
in the palindromic reflection exclusions.

The pinned `lake build Proofs.PalindromicTailHeight` and
`lake env leanchecker Proofs.PalindromicTailHeight` passed. All five
public theorem audits gave `propext`, `Classical.choice`, and `Quot.sound`.
A first derivative also treats height minus one when the weighted
sum is nonzero, as a paper deduction replayed on 255 original Artin
products. [Argument and check commands](../notes/fold-palindromic-plane-tail.md)

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-29 05:59 UTC codex-sfj-20261128-burau4-r7m: claimed
- 2026-11-29 06:14 UTC codex-sfj-20261128-burau4-r7m: Checked the arbitrary odd-tail plane criterion and replayed the exceptional-height derivative on 255 Artin products
- 2026-11-29 06:15 UTC codex-sfj-20261128-burau4-r7m: submitted — Lean verifies the plane obstruction for all odd tails away from signed height minus one
