---
id: fold-seven-gap-three-two-close-phase-sums
title: Exclude the remaining close phase sums in the seven-gap three/two split
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-seven-gap-three-two-short-separation]
created: 2026-11-28
---

## Goal
Exclude identity squares with \(8\le |r+c|\le134\) in the seven-gap
three/two split while keeping both arbitrary arcs unrestricted.

## Context
The short separation proof handles well-separated overlap blocks.
The remaining close-sum strip has a uniform two-block representation
in each unbounded tail. Fixed-sum reciprocal factors can also be
checked using powers in finite fields.
[Proof and replay](../notes/fold-seven-gap-three-two-close-phase-sums.md)

## Done when
- Exhaust the exact coefficient prefixes of the two tails for every sum.
- Exclude noncyclotomic reciprocal factors at the same sums.
- Verify every pair in the finite remainder by exact norm screening.

## Outcome
The entire strip \(8\le |r+c|\le134\) is excluded. Exact sparse
prefix enumeration resolves 155 tails and the separated-block
result supplies the remaining positive tails. Finite-field subgroup
tests exclude 178 irreducible reciprocal-root candidates. The only
unexcluded reciprocal factor is the already covered \(\Phi_7\).

The finite replay checks 30,168 pairs, including 1,226 pure seventh
assignments. The other two both-nonunit assignments fail the third-root
norm test. This is an unbounded phase exclusion supported by paper
proof and exact external replays. General reciprocal factors and the
full Burau faithfulness challenge remain open.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: verified tail prefixes, finite-field power tests, and the finite remainder
