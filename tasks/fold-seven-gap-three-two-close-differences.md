---
id: fold-seven-gap-three-two-close-differences
title: Exclude the remaining close two-arc phase differences at seven gaps
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-seven-gap-three-two-close-phase-sums]
created: 2026-11-28
---

## Goal
Exclude identity squares in the seven-gap three/two split whenever
\(8\le |c|\le134\), where \(c\) is the two-arc connector difference.

## Context
The remaining close differences have a two-block overlap in each
unbounded tail. The sparse prefix replay and the order-dependent
separation bounds cover these tails.
[Proof and exact replay](../notes/fold-seven-gap-three-two-close-differences.md)

## Done when
- Verify the two-block tail cutoffs and three-block overlap coverage.
- Exclude noncyclotomic reciprocal roots in the tails.
- Replay all finite overlaps and record the exact split exclusions.

## Outcome
The entire strip \(8\le |c|\le134\) is excluded for arbitrary
remaining phases and arbitrary lengths and powers in the two
multiple-reflection arcs. The shared sparse C++ engine exhausts
72 two-block tails. The order-dependent separation argument covers
the remaining tails. Exact factorization of 127 common-root
polynomials and a real-conjugate estimate exclude other reciprocal
factors there.

The finite complement contains 21,894 pairs, with 882 pure seventh
assignments. The other 148 nonunit assignments fail at minus one
in 96 cases or at third roots in 52 cases. There are zero survivors.
The paper reductions and exact external replay are independent of
a Lean formalization. Replay and task lint passed.

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
