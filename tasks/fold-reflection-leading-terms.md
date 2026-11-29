---
id: fold-reflection-leading-terms
title: Detect odd reflection words by their cyclic leading terms
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-sweep]
created: 2026-11-29
---

## Goal
Detect an arbitrary-length family of odd reflection words with
nonidentity Laurent matrix square.

## Context
A monomial change of basis makes the root reflection
coefficients cyclically symmetric. The leading trace term
is a signed independent-set sum.
[Trace proof and replay](../notes/fold-reflection-leading-terms.md)

## Done when
- Verify the Laurent change of basis and the leading coefficient.
- Record the exact detected family and test the unresolved cases.
- Check the partial conjugation and a concrete two-ended cancellation.

## Outcome
Paper deductions give the leading coefficient in terms of short
cyclic runs. A trace-one word requires a run of each direction
of length two modulo three after every partial conjugation.
The exact replay verifies the formula on 1,038 necklaces and
checks the length-11 two-ended cancellation example. A length-21
example also passes both extreme tests and the two centered
height moments under up to two partial conjugations, with an
exact trace differing from one. The full transfer trace
condition for longer words remains open.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
