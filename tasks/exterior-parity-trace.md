---
id: exterior-parity-trace
title: Control trace signs on long square runs
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-trace-matchings]
created: 2026-11-29
---

## Goal
Detect mixed signed square-run words through their Laurent traces,
including arbitrarily many exact scalar cancellations.

## Context
[Parity and local defect criteria](../notes/exterior-parity-trace.md)

## Done when
- Determine which eigenbasis indices can occur at the least cost.
- Prove noncancellation under a parity condition.
- Give a separate criterion when scalar orders are finite and local
  defects cost more than the removed scalars.
- Check matrix entries and representative poles.

## Outcome
The paper proof gives a trace pole for runs of length two modulo
three joined by odd extra weights or even positive turns, with no
bound on the number of runs. The least terms only use two eigenbasis
indices and have the same sign. It also gives a separate local
defect test that allows both parities and arbitrary run lengths.

Grouping an odd positive turn with the next square run extends
the parity proof to positive units and arbitrary odd positive
magnitudes in the stated local configurations. The same sign
control admits paired negative units under the listed exit
conditions. The paired-unit second coefficient also gives their
delays in the local defect test.

Lean checks the order inequalities, parity signs, and the sum
inequalities. The short exact Laurent replay verifies the
coefficient inputs and compares predicted trace orders with
direct products in both families.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
