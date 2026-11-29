---
id: exterior-odd-unit-trace
title: Detect cyclic products with odd negative unit runs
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
Find a uniform detection test for odd runs of negative units
between arbitrary positive turns.

## Context
[Odd-run trace and specialization proofs](../notes/exterior-odd-unit-trace.md)

## Done when
- Derive the matrix entries used in the trace at arbitrary run length.
- Identify how the lowest trace coefficient can cancel.
- Give and check detection criteria that survive some cancellations.

## Outcome
The paper proof reduces the first candidate trace coefficient to
a signed matching sum. Equal parity of the positive magnitudes
ensures a trace pole for arbitrary odd negative unit runs.
For mixed parities the $t=-1$ specialization supplies a second
test using two alternating sums. It detects all admissible
products with an odd number of positive turns and all products
whose negative run lengths are one modulo four.

Lean verifies the matching cost and parity identities and the
integer translation and reflection laws. The exact Laurent
replay checks the input identities and examples, including a
four-interval word for which both tests vanish and a later
trace coefficient still detects the word.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
