---
id: exterior-cone-inclusion
title: Remove valuation budgets from normalized-region detection
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-rank-one-gaps]
created: 2026-11-29
---

## Goal
Replace the numerical padding bound by a proper inclusion of the
normalized exterior region and extend recovery at the known
residue-one cancellation.

## Context
[Region inclusion and exact matrix test](../notes/exterior-cone-inclusion.md)
and [residue-one recovery](../notes/exterior-residue-one.md)

## Done when
- Prove a missed point for any region-preserving padded negative core.
- Check how a positive unit can recover a vertical residual.
- Use the actual padding coefficients to resolve the double-delay
  branches and record any remaining exact obstruction.

## Outcome
The paper proof detects all products of region-preserving padded
cores without a numerical padding budget. Each core takes the
outside vector \((t,0,1)\) inside, yielding a point missed by the
padded factor on the region. A positive unit can replace the
recovering positive square whenever the first linear residual
coefficient differs from the second constant.

The actual padding fixes the quadratic coefficient when two
residue-one unit turns delay. A linear or quadratic repair handles
the resulting unbounded family outside one parameter choice. An
exact primal row comparison explains that exception and repairs
it with a left weight or a further right-hand positive turn.

Lean verifies proper inclusion under products, the square-triple
and double-delay coefficient formulas, and the quadratic repair
identity. The short Laurent replay checks the witness, recovery
cases, and the failed row test.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
