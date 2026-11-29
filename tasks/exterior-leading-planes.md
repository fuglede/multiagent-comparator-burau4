---
id: exterior-leading-planes
title: Compose negative runs on their leading planes
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-cone-inclusion]
created: 2026-11-29
---

## Goal
Compose arbitrary negative cores with the residue-one exception
using the leading planes of the primal operators.

## Context
[Leading-plane calculation and exact checks](../notes/exterior-leading-planes.md)

## Done when
- Derive the two-dimensional action of an arbitrary negative core.
- Determine how the exceptional factor and positive factors act
  from these planes.
- Give a cyclic composition criterion and check its first obstruction.

## Outcome
The paper proof gives the minimum valuation and leading action of
an arbitrary negative core from its four pivot minors. The
two-dimensional action of a balanced core is determinant one.
The exceptional factor also acts invertibly when fed by the plane
of a core ending in a square or weight. With rank-one transitions,
one exact scalar per interval determines whether the leading
coefficient survives. A cyclic rotation can omit one zero interval.

Lean checks the determinant-one and rank-one composition identities.
The exact Laurent replay checks the balanced and general formulas,
an unbuffered word with the exceptional factor, and a word with two
zero intervals. The last example requires higher coefficients for
this decomposition.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
