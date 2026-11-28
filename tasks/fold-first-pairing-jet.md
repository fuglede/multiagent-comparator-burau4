---
id: fold-first-pairing-jet
title: Calculate the first signed-height pairing derivative
status: open
area: lean
avenue: algebra
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-third-pairing-path]
created: 2026-11-29
---

## Goal
Give a necessary derivative condition for an actual zero pairing at signed height one.

## Context
The path criterion reduces faithfulness to nonvanishing of actual
folding-word pairings. Their constant term at the negative unit
determines the signed height.
[Signed-height derivative and replay](../notes/fold-first-pairing-jet.md)

## Done when
- Calculate the derivative for both signs of the stable exponent.
- Check the formula in Lean and replay it with original Artin matrices.

## Outcome
Lean verifies both cubic moment formulas and the nonvanishing
corollary for nonpositive heights with nonnegative exponents and
a positive pivot at height at most minus two. The module passed
the Lean build, default kernel replay, and axiom audit. The
original Artin replay passed 610 cases.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
