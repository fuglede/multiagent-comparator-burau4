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

[Exterior-square bounds with positive padding](../notes/exterior-padded-turns.md)

[Bounds for arbitrarily long negative square runs](../notes/exterior-square-runs.md)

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

A second paper argument handles arbitrary positive turns interleaved
with the listed padded negative blocks. It gives explicit bounds on
the first-pair loss and the third-coordinate pole, including two
families with unbounded negative-unit runs. The exact replay checks
the row minors, the sharp losses, and 1,440 mixed padded factors.

Eliminating the moving first column of a negative square run
reduces the remaining jets to powers of one two-by-two matrix.
This bounds every run length and gives the additional padded
families in the square-run note. A short exact replay verifies
the coefficient identities and the three residue cases.
Lean verifies the pivot identity and the compensation coefficient
for every run length. The same recurrence permits arbitrary
powers of H between positive padding steps. A separate paper argument gives a common
projective point for closed attracting-line domains whenever
one of the two generator powers is one or two.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
