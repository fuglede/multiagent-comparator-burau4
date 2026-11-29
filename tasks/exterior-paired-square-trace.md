---
id: exterior-paired-square-trace
title: Reduce paired negative intervals to continued-fraction transfers
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-square-trace]
created: 2026-11-29
---

## Goal
Extend the square trace proof to paired negative units and
track the matrix when a leading trace coefficient vanishes.

## Context
[Paired-unit transfer proof and replay](../notes/exterior-paired-square-trace.md)

## Done when
- Derive the degree-two unit error for a general negative core.
- Find the leading two-dimensional transfers for paired negative intervals.
- Give cyclic detection criteria and check the cases where trace
  or leading entries cancel.

## Outcome
The paper proof extends the third-column cancellation to negative
cores starting in action order with a square or unit. For paired
negative intervals a single change of weights yields explicit
continued-fraction transfers. Their leading matrix can detect a
word even when its trace vanishes at that order. The cyclic
criterion leaves only words with at least two vanishing reset
intervals for further analysis within this family.

A second change of weights repairs arbitrarily many cancelled
groups when all positive turns are delayed units and all groups
cancel, or when the surviving rank-one resets satisfy the stated
parity criterion. The previous two-reset example is included.

Lean verifies the transfer identities and preservation of the
inequality region. The short exact replay checks the coefficients,
the trace cancellation with an invertible transfer product, and
the separate two-reset cancellation.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
