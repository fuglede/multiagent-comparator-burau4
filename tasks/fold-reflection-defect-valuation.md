---
id: fold-reflection-defect-valuation
title: Control leading trace cancellations through transfer projections
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-reflection-leading-terms]
created: 2026-11-29
---

## Goal
Control the trace degree for odd reflection words whose first
turn-run coefficient cancels.

## Context
The polynomial turn matrices split into spectral projections.
Their rank-one terms yield exact scalar orders at the Laurent end.
[Transfer projection argument and replay](../notes/fold-reflection-defect-valuation.md)

## Done when
- Compute the scalar orders and local tied coefficients.
- Derive an all-length exclusion and replay the cancellation cases.

## Outcome
The paper argument proves any trace-one candidate has a singleton
run in both directions. Under the weak local bound the first
remaining coefficient is an exact signed sum over allowed clusters.
The replay passed the projection and scalar identities and 289
transfer traces. For general mixed run lengths it also verifies
the signed coefficient at a universal order bound on 315 more exact
products. An explicit singleton example cancels at the bound and
has nonconstant trace.
Cutting at long runs extends the order bound and excludes any
distinguished run longer than the weighted remaining length plus
three. At the original potential order the periodic test gives
powers of the same coefficient. Exact replay checked 176 cut
congruences, 350 periodic coefficients, and 35 long-run exclusions.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
