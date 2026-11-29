---
id: exterior-square-trace
title: Detect square turns against arbitrary positive magnitudes
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-parity-trace]
created: 2026-11-29
---

## Goal
Allow positive unit turns throughout the trace argument when
the opposite turns are all squares.

## Context
[Square-turn trace proof and replay](../notes/exterior-square-trace.md)

## Done when
- Compute all principal scalar orders and the positive-unit errors.
- Prove that both isolated errors and groups of adjacent errors have
  higher order in the cyclic trace.
- Check exact trace poles in representative cases.

## Outcome
The paper proof detects every signed word with one orientation
of magnitude two and arbitrary magnitudes on the other. When
a positive turn is present it gives the exact trace valuation.
The error of a positive unit followed by squares loses its
degree-two second-column term. The remaining third-column
term is suppressed by the preceding principal vector.
Adjacent errors pay for their incoming scalar by a separate
degree count.

Lean verifies the strict degree count for adjacent errors.
The short Laurent replay checks scalar orders, the error
column, and direct trace products with consecutive units.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
