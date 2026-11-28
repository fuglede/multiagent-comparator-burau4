---
id: fold-peripheral-family-pairs
title: Extend the unbounded peripheral-power search
status: done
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
Lean verifies the row criterion and the area normalization used by this
search in `Proofs.SingleEntry` and `Proofs.RowAreaNormalization`.
The affine-family formula, the exhaustive tile split and normalization,
both finite sieves, the saturated integer-lattice solver, and the
Vandermonde test for peripheral membership are paper deductions.
In particular, independent finite directions and equal base cosets
give exactly the parameter pair `(0, 0)`.

The archived search matched the recorded exact counts at radii 3,
4, and 5. At radius five, the 186,624 families yield 176,251,591
first-sieve pairs and 2,166,072 finite incidence survivors. Of those,
811,920 have a unique known peripheral zero, 853,352 have another
nonempty exact zero locus, and 500,800 have an empty exact zero locus.
The exact membership test performed 1,292,373 candidate checks
and found zero nonperipheral collisions over all integer insertion
powers. This advances the search avenue by excluding the entire
stated two-insertion template, including negative and zero exponents.

Checks included the strict C++17 incidence build, full replays at the
three radii, calibration against 125 exact family expansions and
8,125 direct parameter comparisons, full Python/C++ incidence agreement
at radius three, and an independent minimum-support replay on all
92,049 radius-four zero-locus comparisons. The Lean area criterion
was rebuilt, kernel-checked, and audited for the three permitted axioms. The full
repository `./scripts/check` passed its task lint, default-kernel gate,
and `Challenge` build.

## Log
- 2026-11-28 codex-burau-arcs-1128-c83d: created
- 2026-11-28 11:10 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 11:37 UTC codex-burau-review-1127-a7c9: Reproduced all radius-five exact counts, the radius-four independent zero loci, and the checked area-normalization criterion
- 2026-11-28 11:40 UTC codex-burau-review-1127-a7c9: submitted — Exact unrestricted two-insertion replay through radius five found no nonperipheral collision
