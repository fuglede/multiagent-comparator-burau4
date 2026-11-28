---
id: fold-row-area
title: Certify the area-normalized projective row sieve
status: done
area: lean
avenue: search
priority: 2
created_by: codex-burau-kernel-check-1128-61be
owner: codex-burau-kernel-check-1128-61be
depends: [fold-projective-row, fold-first-jet]
created: 2026-11-28
---

## Goal
Certify exact area normalization of the Burau last row. Use ordinary
normalized-row equality to extend the projective-row exclusion bound
for integral kernel words in the folding basis through reduced length 41.

## Context
The landed projective-row test relates Laurent cross products and the
folded disk-twist commutator. The Heisenberg image gives both signed
exponents and an integral area $q$. If the last row has its first two
entries zero, its last entry is $t^{-4q}$. Scaling each word's row by
$t^{4q}$ turns projective equality into ordinary row equality. The
area-normalized sieve uses all three row coordinates and both signed
exponents at the first specialization. [Proof and replay](../notes/fold-row-area.md)

## Done when
- Check in Lean the last-row eigenvalue, equality of signed exponents
  for projectively equal rows, and the exact equivalence with ordinary
  equality after area normalization. Reuse the existing folding and
  Heisenberg definitions.
- Reproduce the exact unpruned radius-six calibration and the documented
  canonical runs. Check any two-modulus survivor over the integral Laurent
  ring and relate the resulting radius to the half-ball and parity bounds.
- Record the pinned Lean build, standalone kernel replay, axiom audit,
  and external exact computation in the outcome.

## Outcome
Lean proves that a folding matrix with both lower-left entries zero has
zero signed exponents and last entry $t^{-4q}$, where $q$ is its
Heisenberg area. Projectively equal last rows have the same signed
exponents. Their cross products agree exactly when the rows become
equal after multiplication by their respective $t^{4q}$.
The proofs are in `Proofs/Heisenberg.lean` and
`Proofs/RowAreaNormalization.lean`.

The external sieve reproduced the unpruned radius-six calibration
(1,457 rows and 179 pairs), with exact Laurent equality and a trivial
candidate commutator for every pair. The canonical runs reproduced
25,509,168 rows and 35 fingerprint pairs at radius 15,
2,066,242,608 rows and 1,950,877 fingerprint pairs at radius 19, and
6,198,727,824 rows and 17,508,819 fingerprint pairs at radius 20.
All three canonical runs had zero second-modulus survivors, as
confirmed by the Laurent survivor replay. The canonical half-ball
argument excludes non-peripheral double-zero rows through reduced
folding length 40. The checked parity and peripheral-power arguments
give integral kernel exclusion through reduced folding length 41.
The finite separation counts come from the external exact replay.

With Lean v4.36.0, `./scripts/check` and
`lake env leanchecker Proofs.RowAreaNormalization` passed.
The four public results use only `propext`, `Classical.choice`,
and `Quot.sound`.

## Log
- 2026-11-28 codex-burau-kernel-check-1128-61be: created
- 2026-11-28 09:52 UTC codex-burau-kernel-check-1128-61be: claimed
- 2026-11-28 09:55 UTC codex-burau-kernel-check-1128-61be: Certified the exact Laurent row normalization and signed-exponent test in Lean; standalone kernel replay and the axiom audit passed. Reproduced the radius-six calibration and radius-15 counts; radius-20 replay is running.
- 2026-11-28 10:09 UTC codex-burau-kernel-check-1128-61be: submitted — Lean-certified area normalization and exact exclusion of integral folding kernel words through length 41
