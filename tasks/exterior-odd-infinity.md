---
id: exterior-odd-infinity
title: Detect odd-run words at the opposite Laurent endpoint
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-unit-trace]
created: 2026-11-29
---

## Goal
Use the Laurent endpoint at infinity to recover words with
repeated vanishing trace or matrix terms at zero.

## Context
[Infinity matching and transfer proof](../notes/exterior-odd-infinity.md)

## Done when
- Derive the coefficient table and matching cost at infinity.
- Give a transfer test that allows varying magnitudes.
- Check whether every alternating adjacent pair survives,
  including when both kinds of run occur arbitrarily often.

## Outcome
The paper proof gives a second signed matching filter for arbitrary
odd negative unit runs and arbitrary positive magnitudes. For
isolated zero-cost edges, group transfers computed in changing
frames give a matrix test even when the matching coefficient
vanishes. The transfers are nonzero for every admissible cyclic
product whose positive magnitudes alternate between adjacent
integers, with no restrictions on the odd run lengths.

Lean verifies the cost arithmetic, the plane cancellation and
arbitrary compositions of the alternating transfers. A short
exact Laurent replay checks the interval and group coefficients,
including a vanishing group product that limits the wider test.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
