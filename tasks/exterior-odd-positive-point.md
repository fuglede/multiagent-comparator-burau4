---
id: exterior-odd-positive-point
title: Detect odd-run words at the positive rational point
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
Admit arbitrary same-parity jumps in the positive magnitudes
using a rational invariant that tolerates signed Laurent costs.

## Context
[Odd-run detection at the positive rational point](../notes/exterior-odd-positive-point.md)

## Done when
- Verify the Laurent boundary transfer with a signed incoming exponent.
- Prove the rational invariant and strict gain at each interval.
- Verify the cyclic folding transfer and replay the kernel check.

## Outcome
Lean verifies detection at $t=10$ for every nonempty cyclic
odd-run profile whose parity-changing transitions have cost
at least one. All same-parity transitions are allowed, including
arbitrarily negative costs. The proof gives strict growth relative
to the Laurent normalization and transfers to signed folding words.

The pinned build, kernel replay, permitted-axiom audit, and task lint
passed. The cyclic smoke check includes a negative cost, both
magnitude parities, and the empty-product first-order coordinates
at $t=-1$.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
