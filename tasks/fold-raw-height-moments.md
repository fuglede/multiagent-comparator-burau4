---
id: fold-raw-height-moments
title: Certify four raw height moments of a folding kernel word
status: open
area: lean
avenue: algebra
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-half-turn-moments]
created: 2026-11-29
---

## Goal
Use the full height-zero folding jet to constrain signed pivot totals.

## Context
The centered half-turn moments come from two of the raw
height expressions. Use the third diagonal entry to isolate
the cubic raw moment.
[Four raw moments and exact replay](../notes/fold-raw-height-moments.md)

## Done when
- Check four vanishing raw moments in Lean.
- Deduce all signed totals vanish if at most four heights cover the labels.
- Replay the derivative in original Artin coordinates.

## Outcome
Lean proves all four raw moments vanish in a kernel word of
signed stable exponent zero. The checked Vandermonde deduction
forces each signed total to vanish when at most four heights
cover the labels. The kernel and permitted-axiom checks passed,
and the original Artin replay checked 321 cases, including a
five-height example satisfying the moments with nonidentity matrix.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
