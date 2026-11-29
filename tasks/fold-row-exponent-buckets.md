---
id: fold-row-exponent-buckets
title: Extend the peripheral row search by signed exponent
status: open
area: math
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-row-area]
created: 2026-11-29
---

## Goal
Extend the exact peripheral projective-row search by restricting
comparisons to words with the same signed exponents.

## Context
Use the checked area normalization and the existing two-field
and exact Laurent tests.
[Exponent recurrence and coverage](../notes/fold-row-exponent-buckets.md)

## Done when
- Match existing calibration pairs and exact Laurent replay.
- Enumerate the half-radius-21 representatives with complete
  signed-exponent coverage and replay every surviving pair.

## Outcome
The calibrated run covered 18,596,183,472 representatives in
925 exponent groups. An independent count checked every group.
No pair survived both field comparisons. The existing Lean
reduction then excludes integral kernel words through folding
length 43. The finite separation result is external exact
computation.

Radius 22 completed all 55,788,550,416 canonical rows in
1,013 signed exponent groups. The independent breadth-first
recurrence agrees with every group and with the complete
total. There are 204,054,263 fingerprint pairs and
no pairs surviving the second field. With the checked
parity and peripheral-power reductions, this excludes
integral kernel words through folding length 45.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
