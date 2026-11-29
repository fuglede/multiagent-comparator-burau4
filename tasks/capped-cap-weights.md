---
id: capped-cap-weights
title: Combine the weighted boundary-push matrices for all cap choices
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-three-caps, capped-boundary-deletions]
created: 2026-11-28
---

## Goal
Give explicit three-by-three matrices for the common normal subgroup and use their joint linear parts to strengthen the signed-power tests.

## Context
[Weighted frame and joint leading coefficients](../notes/capped-cap-weights.md)

## Done when
- Derive and verify the weighted frames on independent Artin products.
- Determine exact ranks for the early simultaneous leading terms.
- Certify the quartic obstruction in Lean.

## Outcome
The weighted Fox action on three normalized spokes gives a
single row formula for all five cap choices. A paper argument
reduces an integral kernel to a nontrivial balanced free word
with identity products in all five frames. The frame checks
use exact Laurent multiplication. The combined fourth
deletion and cap matrices have full rank on the degree-four
Lie terms using all three generators. The degree-five
space left undetected by these leading maps has dimension
four. The Lean certificate checks the quartic minor and a
scaled left inverse. It passes the independent kernel checker
with the permitted axioms.

The exact twenty-three-syllable replay excludes all 5,027
circulation lattices from 30,724 templates. Twenty-seven lattices
fail the simultaneous fifth-order conditions and four more fail
the direct sixth-order deletion and Laurent tests. The four
sixth-order exclusions were also reproduced from the independent
deletion solver's exponent bases.

The combined rational basis calculation and final root tests
give shorter checks of individual lattices. The stopped
twenty-four-syllable computation excludes 14,133 of 14,424
lattices. A univariate negative discriminant excludes its
first sixth-order survivor. A sum of two squares rules out
one recorded twenty-five-syllable basis. The exact checks
reproduced the univariate exclusion in both engines and
checked the latter contradiction from the recorded equations.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
