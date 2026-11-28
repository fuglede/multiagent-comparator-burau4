---
id: fold-two-pivot-pairing
title: Exclude two-power pivots at all stable lengths
status: open
area: python
avenue: algebra
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-third-pairing-path, fold-one-pivot-pairing]
created: 2026-11-29
---

## Goal
Exclude pairing zeros on reduced paths with exactly two nonzero
single-generator vertex powers and arbitrary stable run lengths.

## Context
The signed height test leaves two run patterns at each of two
signed exponents. Exact spectral expansions make the pairing a
Laurent numerator with affine support.
[Reduction and exact replay](../notes/fold-two-pivot-pairing.md)

## Done when
- Verify the reductions to the two matrix families.
- Check the projectors and signed powers.
- Run the four residue and support checks and report their scope.

## Outcome
Paper reductions and exact Laurent computations exclude all
82,944 residue classes in the four families. The computation
permits arbitrary nonzero integer pivot powers and arbitrary lengths
of the stable runs. All projector and support calibrations
passed. The arbitrary-path nonvanishing condition remains open.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
