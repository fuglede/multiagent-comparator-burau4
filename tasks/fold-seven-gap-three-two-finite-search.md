---
id: fold-seven-gap-three-two-finite-search
title: Reduce the seven-gap three/two split to a finite exact search
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-seven-gap-three-two-reciprocal-bound, fold-seven-gap-three-two-opposite-phases]
created: 2026-11-28
---

## Goal
Give a finite exact decision procedure for the seven-gap three/two
split with arbitrary connector phases and interior words.

## Context
The existing affine-line reduction leaves infinitely many pairs on
each exceptional line. Eisenstein arguments remove such lines from
the support patterns. Two Laurent poles and a plane-entry span give
a finite recovery procedure at every remaining pair.
[Proof and replay](../notes/fold-seven-gap-three-two-finite-search.md)

## Done when
- Bound the nonreciprocal phase exceptions and combine with the
  reciprocal bound and seventh-factor exclusion.
- Account for the remaining free simple phases and both arbitrary arcs.
- Replay exact recovery controls and the finite phase-box screen.

## Outcome
Nonreciprocal exceptions outside the separately excluded opposite-phase
line require a finite phase box. Away from the three overlap strips its
radius is at most 17^21, and a single overlap gives radius at most
17^29. Multiple overlaps give radius at most 14. The previous
reciprocal bound fits within the resulting box.

Two exact Laurent pole tests and the plane-entry span give a finite
decision procedure at each pair. The external replay checked both
known unit-axis factorizations at four pairs and excluded all 18,625
representative phase pairs through radius 96. The larger theoretical
box remains to be checked. The results use paper deductions and exact
external arithmetic outside Lean.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: completed the finite reduction and replayed exact recovery and bounded factorization
