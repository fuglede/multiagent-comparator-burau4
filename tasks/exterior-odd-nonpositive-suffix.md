---
id: exterior-odd-nonpositive-suffix
title: Detect unrestricted nonpositive-cost suffixes
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-unequal-negative]
created: 2026-11-29
---

## Goal
Allow a previously certified interval list to be followed by any nonpositive-cost run.

## Context
[Unrestricted nonpositive-cost suffixes](../notes/exterior-odd-nonpositive-suffix.md)

## Done when
- Prove an invariant norm estimate for every nonpositive incoming cost.
- Compose the estimate after an existing certificate and transfer it to cyclic words.
- Build and replay the proof, then check a cyclic example with cancelling signs.

## Outcome
Lean proves that a certified prefix may be followed by any nonpositive
suffix. The proof bounds the maximum of the first two absolute
coordinates and applies at both rational specializations.

The pinned builds, two kernel replays, permitted-axiom audit and
task lint passed. Exact folding checks include consecutive equal
negative costs with opposite coupling signs and identity first-order
coordinates, and a suffix mixing zero and negative costs. Both checks
pass at each rational point.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
