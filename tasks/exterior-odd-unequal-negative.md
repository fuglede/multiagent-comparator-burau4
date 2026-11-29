---
id: exterior-odd-unequal-negative
title: Detect runs of unequal negative-cost pairs
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-zero-triples]
created: 2026-11-29
---

## Goal
Detect adjacent negative costs by dominance when their magnitudes
are distinct. Iterate the pair estimate whenever it restores the
lower bound on the second coordinate.

## Context
[Consecutive negative costs with unequal couplings](../notes/exterior-odd-unequal-negative.md)

## Done when
- Check both orderings of two unequal negative costs.
- Verify the second-coordinate lower bound for the dominating first coupling.
- Verify arbitrary cyclic composition, the signed transfer, and the kernel replays.

## Outcome
Lean verifies both orderings of a pair of distinct negative
costs. When the larger coupling is first, the pair retains the
lower bound on the second coordinate. A positive-cost interval
can therefore initialize a run of arbitrarily many such pairs,
with a possible terminal pair of either ordering or a final
single negative interval.

The pinned build, two separate kernel replays, permitted-axiom
audit, and task lint passed. The cyclic checks used a pair of
costs \((-1,-2)\) with empty-product first-order coordinates,
a run of five negative costs, and concatenation of the run with
a zero-cost triple.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
