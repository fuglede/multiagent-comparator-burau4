---
id: fold-seven-gap-three-connector-unit-end-difference
title: Exclude end phase difference one in the seven-gap three-arc connector
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-seven-gap-palindromic-three-connector]
created: 2026-11-28
---

## Goal

Exclude identity squares at seven odd gaps with two multiple-reflection
arcs separated by three and two single-reflection arcs, when the outer
phases of the three-arc connector differ by one in absolute value.

## Context

The large-gap norm argument extends to the new overlap using a larger
coefficient budget. A single reducible overlap among the finite
residuals gives an impossible negative axis norm.
[Proof and exact replays](../notes/fold-seven-gap-three-connector-unit-end-difference.md)

## Done when

- Verify the overlap constraints for every short-connector phase difference.
- Verify the exceptional norm and both symbolic axis recoveries.
- Account for all interior powers and both orders of the two arbitrary arcs.

## Outcome

Both symbolic connector and axis identities pass. The large-gap
prefix certificate rules out nonreciprocal splitting, and an
irreducible quintic obstructs any reciprocal factor. Exact modular
factor degrees certify 67 finite overlaps. In the remaining case
the two-quintic split gives a negative norm on the unit circle.
The pole reconstruction forces a trivial arc for either unit
coordinate, with all interior powers unrestricted.

The result is a paper proof with exact Python checks outside Lean.
Phase differences of absolute value greater than one remain open
in general.

## Log

- 2026-11-28 codex-burau-review-1127-a7c9: proved both signs and replayed the symbolic axes, large-gap prefix certificate, and finite residuals
