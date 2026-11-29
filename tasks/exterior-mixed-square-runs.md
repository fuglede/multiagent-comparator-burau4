---
id: exterior-mixed-square-runs
title: Control mixed negative runs by a residual coefficient inequality
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-bare-turns]
created: 2026-11-28
---

## Goal
Pool the positive padding across mixed negative turns by tracking
one inequality in the moving exterior-square residual coordinates.

## Context
[Mixed negative-run proof and exact replay](../notes/exterior-mixed-square-runs.md)

## Done when
- Compute the first two residual coefficients for all three block types.
- Prove the common area inequality and recover the first pair after a collision.
- State the padding budget and check the coefficient identities and both final stages.

## Outcome
The paper proof handles arbitrary products of negative squares, paired
negative units enclosing a multiple of three squares, and square runs
of length two modulo three with an extra weight at each end. It uses
one padding count for the whole mixed run. The integer area of the
residual jet is nondecreasing through every block, and its endpoint
inequality excludes cancellation of the recovery coefficient.
Lean verifies all three area inequalities and the recovery conclusion.
The exact replay checks the moving residual jets for both values of
the incoming pivot constant and for each final operator type.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
