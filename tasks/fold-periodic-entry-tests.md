---
id: fold-periodic-entry-tests
title: Solve the Laurent row and entry tests for periodic folding products
status: open
area: python
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-periodic-reflection-blocks, fold-projective-row, fold-single-entry]
created: 2026-11-28
---

## Goal
Test products of periodic reflection blocks with arbitrary signed
powers for a nontrivial projective row or single-entry witness.

## Context
The spectral projector expansion gives exact affine degree
constraints. Exact free reduction of periodic spans allows
testing whole solution lattices without expanding every power.
[Reduction and replay](../notes/fold-periodic-entry-tests.md)

## Done when
- Derive the tests in the normalized frame and check both
  against the original Artin matrices.
- Solve for the signed exponents and verify each solution
  lattice using exact samples.
- Archive counts and report any integral witness.

## Outcome
The exact row and single-entry replays for three and four
blocks yielded only trivial braid commutators. The four-block
row test covered 82,944 templates and 55,178 exact samples.
The four-block entry test covered 40,176 templates and
439,026 exact samples. Powers were unrestricted in all four
replays. The scripts also checked 3,600 direct row cases and
6,300 direct entry cases. These are exact computations on
the stated families.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
