---
id: exterior-trace-matchings
title: Recover several leading cancellations in the cyclic trace
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-leading-planes]
created: 2026-11-29
---

## Goal
Recover the leading-plane example with two vanishing intervals
and handle arbitrarily many occurrences in the same trace family.

## Context
[Trace proof and short exact replay](../notes/exterior-trace-matchings.md)

## Done when
- Compute the first nonzero trace terms after the leading tie.
- Prove that the terms at the lowest candidate order have nonzero sum
  for arbitrary sequences in the stated family.
- Check the inputs, the positivity recurrence, and representative
  products with several cancellations.

## Outcome
The paper proof gives the exact pole order for every nonempty
product of the displayed factors, with arbitrary weights and
arbitrarily many tied intervals. The coefficient 34 after the
first tie controls the competing dimer terms. The contributions
of those terms have a positive weighted matching sum, even when
some tied contributions have a negative sign.

Lean verifies the positivity recurrence and the cycle estimate.
The exact Laurent replay checks the eigenspace change, the first
two input coefficients in the tied case, and the trace formula
on short cyclic products.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
