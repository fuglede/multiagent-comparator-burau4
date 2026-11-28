---
id: fold-even-gap-low-degree
title: Exclude diagonal degree two for every even reflection gap count
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-four-reflection-gaps]
created: 2026-11-28
---

## Goal
For an odd reflection involution with any even number of odd gaps,
exclude upper Laurent degree two for each normalized diagonal
difference. In degree three, reduce the first diagonal difference
to an explicit list of three polynomials.

## Context
Write the first diagonal difference as $(u+2)Q(u)$, where
$u=z+z^{-1}$, after even-gap normalization. Two specializations
and a rank-one derivative give $Q(0)$ in $\{0,1\}$ and integer-square
values at $u=2,-2$. Positivity on the unit circle supplies another
constraint on degree-three diagonals. A third specialization at a
primitive cube root of $z$ reduces the options to three polynomials.
[Paper argument and exact replay](../notes/fold-even-gap-low-degree.md)

## Done when
- Verify the two specializations and the rank-one derivative,
  including integral normalization and signs. Verify the cube-root
  transposition and its diagonal constraint.
- Derive the degree-two exclusion and the degree-three list for an arbitrary even gap count.
- Replay the derivative and involution controls. Record the line
  between the paper deductions and exact arithmetic checks.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
