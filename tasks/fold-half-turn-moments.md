---
id: fold-half-turn-moments
title: Certify centered height moments of half-turn kernel words
status: open
area: lean
avenue: algebra
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-first-pairing-jet]
created: 2026-11-29
---

## Goal
Derive a height-moment screen for exact odd reflection-square searches.

## Context
Combine the signed-height matrix derivative with the checked
Heisenberg quotient to screen odd trace-one candidates.
[Moment equations and replay](../notes/fold-half-turn-moments.md)

## Done when
- Check the first and third centered height conditions in Lean.
- Reproduce the signed formula with original Artin matrix arithmetic.

## Outcome
Lean proves the first and third centered height moments vanish
for a kernel half-turn square and for an odd trace-one matrix.
The original Artin replay passed 362 examples and exhibits a
nonidentity square satisfying both conditions. The Lean build,
default kernel replay, and axiom audit passed.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
