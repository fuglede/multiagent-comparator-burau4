---
id: fold-third-pairing-path
title: Certify the outer-pairing reduction along folded paths
status: open
area: lean
avenue: algebra
priority: 1
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-low-span-cycles, fold-outer-pairing, fold-hnn-orbit]
created: 2026-11-28
---

## Goal

Express the faithfulness criterion as nonvanishing along actual
Britton-reduced paths and certify the Laurent recurrence at all lengths.

## Context

The third-pairing criterion provides the unconditional algebraic
reduction. The folded HNN decomposition and six-cycle transfer
identify the edge frames and the turn coefficients.
[Path criterion and verification](../notes/fold-third-pairing-path.md)

## Done when

- Check the shear difference and the resulting equivalence in Lean.
- Construct the integral Laurent edge recurrence for actual paths and
  certify the even-length exclusion and the negative-unit height test.
- Record which deductions still leave the long odd-length case open.

## Outcome

Lean checks the Britton classification, the fixed subgroup of the
shear, and the equivalence with nonvanishing on reduced paths of
length at least two. The norm-one Laurent recurrence applies to those
paths. Positive even lengths have nonzero pairing. The specialization
at the negative unit forces an orthogonal pair of orbit axes to
differ in height by one. The pinned project build, module kernel
replay, and axiom audit passed.

A paper argument raises the lower bound on the total span of a
six-edge cycle of actual axes to 20. This also applies to the first
possible odd-length path closed by an additional orthogonal pair.
Exact Laurent examples disprove both strict two-ended leading
noncancellation and the independent last-turn divisibility test.
The nonvanishing condition for general long odd paths remains open.

## Log

- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
