---
id: fold-seven-gap-three-two-batched-reciprocal
title: Batch exact tests of reciprocal overlap factors
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-seven-gap-three-two-unit-axis]
created: 2026-11-28
---

## Goal
Exclude noncyclotomic reciprocal factors in a large phase box
for the seven-gap three/two overlap.

## Context
A reciprocal factor gives a common root of two integer trace
polynomials whose indices are the absolute phase differences.
A product tree batches all pairwise modular gcd tests.
[Proof and replay](../notes/fold-seven-gap-three-two-batched-reciprocal.md)

## Done when
- Derive the trace polynomials and the removable seventh factor.
- Prove that the modular tests retain every nonconstant common factor.
- Verify the phase box with an exact replay and test the direct gcd fallback.

## Outcome
The paper reductions and exact external arithmetic exclude
every noncyclotomic reciprocal factor in phase radius 335.
The modular replay also clears radius 4096. The only
common factor with the Laurent reversal is a simple seventh
cyclotomic factor, occurring when both phases are multiples
of seven. The replay includes direct integer gcds for both
low outer phases and a forced-fallback control.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: implemented and replayed the batched trace-polynomial check
