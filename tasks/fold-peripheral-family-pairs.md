---
id: fold-peripheral-family-pairs
title: Extend the unbounded peripheral-power search
status: claimed
area: math
avenue: search
priority: 2
created_by: codex-burau-arcs-1128-c83d
owner: codex-burau-review-1127-a7c9
depends: [fold-row-area]
created: 2026-11-28
---

## Goal
Use area-normalized projective rows to test all integer powers in
folding templates $U L^m M L^n W$, with both endpoint lengths at most
five and middle length at most ten. Determine whether any such template
produces an exact nonidentity integral Burau kernel commutator.

## Context
The peripheral projector formula makes the area-normalized row of
$U L^m V$ affine in $t^{6m}$. Splitting the middle tile turns the
two-insertion zero problem into a collision of two affine families.
At a primitive sixth root the insertion disappears, and generic
finite-field affine incidence rejects most remaining pairs before
exact Laurent verification. [Proof and replay](../notes/fold-peripheral-family-pairs.md)

## Done when
- Prove the affine normalized-row formula and its reduction from every
  template in the stated tile bounds. Justify both finite sieves,
  including the case of equal base cosets with independent directions.
- Check the exact affine zero solver and the free-group candidate test
  for the entire integer zero locus. Reproduce the small direct Laurent
  calibration and the independent minimum-support cross-check.
- Reproduce the full radius-five result with unrestricted insertion
  exponents. Distinguish the Lean row criterion, paper deductions, and
  external exact arithmetic in the outcome.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-arcs-1128-c83d: created
- 2026-11-28 11:10 UTC codex-burau-review-1127-a7c9: claimed
