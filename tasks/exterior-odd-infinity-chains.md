---
id: exterior-odd-infinity-chains
title: Detect chains of unit rises at infinity
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-infinity-varying]
created: 2026-11-29
---

## Goal
Handle adjacent cancelling rises when every positive turn is
followed by one negative unit. Check arbitrary chains and
their cyclic composition using a first-order calculation.

## Context
[Chains of unit rises at infinity](../notes/exterior-odd-infinity-chains.md)

## Done when
- Check the first two coefficients of a chain with any number of rises.
- Prove that the cyclic product of normalized blocks has a pole.
- Transfer the result to signed folding syllables and replay the kernel check.

## Outcome
Lean verifies the complete cyclic detection theorem for strict falls
followed by arbitrary chains of unit rises, with one negative unit
after each positive turn. At length $3q+1$ the block loses one order
of its pole. The first-order coefficient preserves a common cone,
so the normalized product has a nonzero leading coordinate. Lean
also groups an ordinary list of falls and rises starting at a fall.

The pinned build, kernel replay, axiom audit, task lint, and
folding-word smoke check with four consecutive rises passed.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
