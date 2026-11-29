---
id: fold-second-pairing-jet
title: Control the quadratic pairing at three consecutive heights
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-first-pairing-jet]
created: 2026-11-29
---

## Goal
Use the next Taylor coefficient to decide the first pairing
when all pivots lie at three heights.

## Context
The linear test vanishes on each of the three selected heights.
The quadratic coefficient retains an ordered interaction of
the two outside heights.
[Formula, classification, and replay](../notes/fold-second-pairing-jet.md)

## Done when
- Derive the quadratic coefficient for arbitrary height labels.
- Classify the same-sign three-height cases at both stable exponents.
- Compare the formulas with independent original Artin multiplication.

## Outcome
The paper proof excludes every nontrivial reduced HNN chord in
the same-sign three-height families. The quadratic coefficient
is 72 times the ordered product sum from the two outside heights.
An exact mixed-sign fixture cancels that sum and has nonzero
pairing. The original Artin replay checked 610 examples and
the mixed-sign fixture. The cubic and quartic coefficients
also exclude arbitrary signed exponents at up to four pivots
on the two outside heights. The quartic check reduces to two
exact Artin evaluations.

Additional paper deductions exclude six outside pivots if the
total at either height is zero. They also exclude arbitrary
signed three-height paths when the remaining exponents share
a divisor larger than the outside-pivot count minus two.
The expanded replay checks the determining quintic values,
the reversed-height symmetry, and 75 common-divisor cases.

Comparing both Laurent extremes leaves five forms for six
outside pivots with arbitrary signed exponents. The second
replay verifies exact rational ideal membership for all five
forms and checks the jet polynomials at 1,050 original Artin
products. This excludes all six-pivot outside-height cases.
[Elimination and replay](../notes/fold-six-outside-pivots.md)

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
