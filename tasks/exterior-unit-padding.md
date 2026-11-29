---
id: exterior-unit-padding
title: Admit positive unit turns in the exterior-square padding
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-mixed-square-runs]
created: 2026-11-29
---

## Goal
Admit arbitrary occurrences of positive units within the padding
around a mixed negative core, including a positive unit directly
against the core.

## Context
[Proof and short exact replay](../notes/exterior-unit-padding.md)

## Done when
- Derive the normalized positive unit state and its residual area.
- Bound the loss of a mixed core on that state, including collisions
  when its initial area can be negative.
- Check the endpoint alternatives and the strict drop on the seed.

## Outcome
The paper proof allows arbitrary positive unit turns inside the
padding. A positive unit immediately against a mixed core gives one
unit of padding and changes the tested residual line. Where its
initial area can be negative, either the first linear coefficient
survives or the first weighted block restores nonnegative area.
Opposite residual constants also allow an unpaired negative unit
after any number of square triples in action order. A terminal unit
followed by square triples can recover a vertical residual without
a compensating positive square.

The pair valuation bounds add even when a factor increases the
valuation, so the padding may be pooled across the cyclic word.
Each pair of consecutive positive units supplies one unit of
padding.

Lean verifies both area formulas and the two endpoint rules. The
exact Laurent replay verifies the normalized state, sharp loss with
the first pivot canceled in each recovery case, and representative
seed powers. This supplies a mixed-word criterion with positive units
and leaves unrestricted cyclic signed words as the remaining case.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
