---
id: fold-seven-gap-three-two-small-phase-sums
title: Exclude small fixed phase sums in the seven-gap three/two split
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-seven-gap-three-two-finite-search]
created: 2026-11-28
---

## Goal
Exclude identity squares with \(2\le |r+c|\le 7\) in the normalized
seven-gap three/two connector split, with unrestricted interiors of
both arbitrary arcs.

## Context
The finite-search reduction bounds the phase exceptions but leaves
most of its theoretical box unchecked. Fixed sums make the overlap
polynomial a two-block expression beyond explicit endpoints.
[Proof and replay](../notes/fold-seven-gap-three-two-small-phase-sums.md)

## Done when
- Certify both unbounded phase tails at each fixed sum and check the
  possible reciprocal factors.
- Verify the remaining intervals by exact overlap and norm tests.

## Outcome
All cases with \(2\le |r+c|\le 7\) are excluded. The positive and
negative tails for each positive sum admit only two normalized
polynomials of the same Laurent norm, as certified by an exact
prefix enumeration with rational Toeplitz tests. Exact algebraic
power tests exclude noncyclotomic reciprocal factors, and phase
inversion covers the negative sums.

The exact finite screen checked 527 pairs, including 20 pure seventh
assignments and 12 remaining both-nonunit assignments. All are
excluded by the cited proofs or local and global norm tests.
This is a paper proof with exact external arithmetic. The general
three/two phase problem remains open.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: proved both phase tails and replayed all six finite intervals
