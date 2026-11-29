---
id: exterior-rank-one-gaps
title: Allow rank-one residual blocks inside negative runs
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-unit-padding]
created: 2026-11-29
---

## Goal
Extend the interior mixed-run rules to additional unit turns and
weights using their rank-one residual actions.

## Context
[Rank-one area calculation and exact replay](../notes/exterior-rank-one-gaps.md)

## Done when
- Compute the output area and leading pair for the new blocks.
- Give a composable padding bound with the positive unit cases.
- Verify the arithmetic and replay the sharp recovery cases.

## Outcome
The paper proof admits single units and weights followed by
square runs under explicit leading-pair inequalities. It admits
paired units around lengths two modulo three and around lengths
one modulo three with a following square. The extra square
restores area after the known interior cancellation.

The residue-two pair followed by four squares also admits a
vertical input. It uses one more common degree and resets the
leading direction to horizontal with nondecreasing area.

The leading-pair tests and signed valuation bounds compose with
the earlier positive padding rules. Lean verifies the area laws
and the paired-unit output coefficients. The exact replay checks
both recovery modes and a mixed product of the new blocks.
Two exact vertical test vectors with the same initial constant
and linear coefficients give different leading directions and
opposite signs of area after the residue-one block. Controlling
that case requires more input coefficients.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
