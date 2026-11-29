---
id: exterior-odd-unit-jets
title: Resolve four odd-run intervals with first-order specialization
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-unit-trace]
created: 2026-11-29
---

## Goal
Recover the odd-run cases where both the leading trace and
the integer specialization cancel, starting with four intervals.

## Context
[First-order specialization proof](../notes/exterior-odd-unit-jets.md)

## Done when
- Give the first-order matrix coefficients and their composition law.
- Relate their four-interval cancellation to the trace matching test.
- Check the proof's arithmetic and its input identities.

## Outcome
The paper proof represents the first derivative near $t=-1$ by an
integer scalar and row in addition to the specialization coordinates.
Their composition takes one update per interval. For a four-interval
product, simultaneous vanishing of these coordinates and the leading
trace coefficient would imply that a positive integer divides a
strictly smaller positive integer. Thus every admissible product
of four odd negative unit runs is detected, with arbitrary run
lengths and positive magnitudes.

Lean verifies the relevant coordinate formulas and the divisibility
contradiction. Exact Laurent arithmetic checks the generator
coefficients, their composition, and examples that require
both the trace and derivative tests.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
