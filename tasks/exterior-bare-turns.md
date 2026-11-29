---
id: exterior-bare-turns
title: Control isolated bare positive turns with exterior-square coefficients
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-turns]
created: 2026-11-28
---

## Goal
Extend exterior-square detection to isolated bare positive turns whose
magnitude is greater than two.

## Context
[The second-order clearing argument](../notes/exterior-bare-turns.md)

## Done when
- Account for the reachable state with vanishing first constant and derivative.
- Prove recovery between clearing blocks and identify the supported turn lists.
- Verify the exceptional coefficients and the reset input bounds by exact arithmetic.

## Outcome
The paper argument handles an isolated bare positive turn of magnitude
three or four between clearing steps, with arbitrary positive square
turns on its two sides. With the two negative-unit clearing blocks
omitted, the bare magnitude has no upper bound. The exact replay
reproduces the two-loss example, checks 99 higher-weight quadratic
coefficients, and tests 1,440 clearing intervals.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
