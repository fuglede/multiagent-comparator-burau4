---
id: fold-seven-gap-three-two-integer-norm-bound
title: Bound reciprocal overlap roots using an integral norm
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: []
created: 2026-11-28
---

## Goal
Give a practical exact phase cutoff for noncyclotomic reciprocal roots
of the seven-gap three/two overlap.

## Context
The reciprocal equations give two trace polynomials for the same
algebraic integer. Pointwise radius bounds then restrict the conjugates
to two regions that are testable with products of cyclotomic traces.
[Proof and replay](../notes/fold-seven-gap-three-two-integer-norm-bound.md)

## Done when
- Prove the radius and angular restrictions for all phase signs.
- Verify explicit integer polynomial bounds on both allowable regions.
- Deduce a cutoff for noncyclotomic common roots of the overlap and its reversal.

## Outcome
Every noncyclotomic common root forces \(\max(|r|,|c|)<336\).
The proof uses integer polynomials of degrees 9 and 53. In each phase
class their values at every conjugate are nonzero and have modulus
less than one, contradicting the integer norm. The exact replay checks
13,000 and 9,040 product cells plus 2,640 angular exclusion cells.

This is a paper proof with exact rational arithmetic outside Lean.
A separate finite check applies to the square of radius 335.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: proved the reciprocal cutoff and replayed both exact product certificates
