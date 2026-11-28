---
id: fold-five-edge-double-pivot
title: Exclude one two-power pivot at five stable edges
status: open
area: math
avenue: search
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-outer-pairing]
created: 2026-11-28
---

## Goal
Exclude exact first-pairing zeros on five-stable-edge folding words with one two-power vertex label and three single-power labels, for every admissible integral exponent.

## Context
The first open chord equation is at stable length five. Allowing one vertex label to use both generators extends the single-power configurations to a larger family with no exponent bound. The projector expansion, modular filters, exact Laurent-support search, and symbolic use of the first two jets at `t=-1` are described in the [proof and replay](../notes/fold-five-edge-double-pivot.md).

## Done when
- Verify the Britton-reduced family and all 216 shape choices.
- Reproduce the two finite-field sieves, compare them with the Laurent modes, and check the scalar and formal factor identities.
- Reproduce the exact support exclusions and the second-jet certificates for shapes 52 and 162. Check all shard and case counts and retain the scope of the result in the outcome.

## Outcome
An exact computation excludes all 216 shapes. The modulo-six sieve retains 73,476 cases. The support solver excludes 214 shapes, covering 72,684 cases, and two symbolic first- and second-jet identities exclude the other two shapes. Independent support replay confirmed the 792 cases of those two shapes. The code checks 648 normalized pairings against direct Laurent Burau multiplication and verifies the modular residue, affine-lattice, and factorization controls described in the notes. This extends the first-pairing exclusions at stable length five to one double pivot. Arbitrary vertex labels and the challenge theorem remain open.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created
