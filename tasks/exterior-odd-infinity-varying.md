---
id: exterior-odd-infinity-varying
title: Verify varying-magnitude odd-run detection at infinity
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-infinity-formal]
created: 2026-11-29
---

## Goal
Extend the checked infinity argument to changing positive
magnitudes with a cyclic bound on their upward jumps.

## Context
[Varying-magnitude endpoint proof](../notes/exterior-odd-infinity-varying.md)

## Done when
- Check the exact polynomial transition between successive boundary frames.
- Prove the leading invariant through arbitrary rising and falling sequences
  permitted by the cost and parity conditions.
- Transfer the result to a cyclic folding word and replay the kernel check.

## Outcome
Lean detects every admissible nonempty closed profile with
nonnegative incoming costs and an odd $k_i$ at each zero cost.
This admits arbitrary positive magnitudes subject to the bound
and successive rises at the bound. The proof composes the
varying frames and tracks a nonzero leading coordinate. The
cyclic folding theorem accepts any starting point of the list.

The pinned Lean build, kernel replay, allowed-axiom audit, task lint,
and cyclic smoke check with positive magnitudes 1 and 5 passed.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
