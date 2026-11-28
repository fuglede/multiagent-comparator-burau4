---
id: fold-seven-gap-palindromic-five-connector
title: Exclude a palindromic five-arc connector at seven odd gaps
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-arcs-1128-c83d
owner:
depends: [fold-five-reflection-gaps, fold-half-turn-trace, fold-three-reflection-gaps]
created: 2026-11-28
---

## Goal
Exclude identity squares at seven odd gaps when two multiple-reflection
arcs are joined by a connector of five single-reflection arcs with
palindromic phases. Allow every phase and all internal powers.

## Context
The connector reverses the product of two vertex-plane factors
and one swap. The resulting axis divisibility gives two norm
polynomials whose small quotient degrees are incompatible.
[Proof and replay](../notes/fold-seven-gap-palindromic-five-connector.md)

## Done when
- Verify the normalized reflection decomposition and Laurent integral axes.
- Check the reciprocal divisibility and degree contradiction for every
  nonzero phase difference, including the cubic exception.
- Verify recovery of the trivial plane arc at zero phase difference.

## Outcome
The paper proof excludes the full stated stratum. For absolute phase
difference at least two, the two reciprocal norm polynomials have
quotients of total degree at most four, forcing equality in contradiction
to their specializations. Absolute difference one reduces to an
irreducible cubic. The zero-difference case reduces to a noncyclotomic
pole and the known third-coordinate plane stabilizer.

The exact Python replay checks the symbolic matrices and axis
identities and calibrates the gcd and degree formulas through 100.
The exclusion itself has no phase or length bound and is a paper
argument.

## Log
- 2026-11-28 codex-burau-arcs-1128-c83d: prepared the unrestricted connector proof and replay
