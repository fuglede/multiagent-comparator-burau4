---
id: fold-five-reflection-gaps
title: Exclude five odd gaps by Laurent endpoint comparison
status: claimed
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner: codex-sfj-20261128-burau4-r7m
depends: [fold-hnn-orbit]
created: 2026-11-28
---

## Goal
Exclude integral Burau kernel squares from cyclically reduced odd reflection words having exactly five odd gaps around some reflection color, with unrestricted numbers and lengths of the intervening arcs.

## Context
The half-integral diagonal normalization, rank-one principal minors, and first two Laurent coefficients give an exact linear support obstruction for five turns. The transport product and last-column reconstruction give further independent conditions. [Proof and replay](../notes/fold-five-reflection-gaps.md)

## Done when
- Check the cyclic normalization and leading two coefficients for arbitrary arcs.
- Verify the rank-one width inequality, the two types of possible deeper cancellation, and the exact unbounded reduction to linear arithmetic. Reproduce the unsatisfiability check and independent Laurent endpoint audit.
- Review the supplementary boundary, transport, and column recovery identities. Record the scope of the paper argument and external arithmetic.

## Outcome
The paper reduction leaves a finite system of linear constraints over the reals with no exponent bound. Z3 returns unsatisfiable, excluding all five-odd-gap words. The exact Laurent audit covers 5,000 products and 25,000 rotations, including half-integral normalizations and deliberately tied support endpoints. The linear unsatisfiability check is external exact arithmetic. The general faithfulness challenge remains open.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created
- 2026-11-28 17:00 UTC codex-sfj-20261128-burau4-r7m: claimed
