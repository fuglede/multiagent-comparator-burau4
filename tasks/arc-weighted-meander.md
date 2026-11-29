---
id: arc-weighted-meander
title: Express the four-strand pairing on the weighted lane path
status: open
area: python
avenue: topology
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-width-two]
created: 2026-11-28
---

## Goal
Compute the Laurent pairing directly from the alternating path in
the two return involutions, and test whether a raw extremal exponent
must survive when the value at minus one vanishes.

## Context
The normalized return maps already give the test arc and its
geometric length. The weighted path also gives the deck change
and crossing term at each edge.
[Formula and replay](../notes/arc-weighted-meander.md)

## Done when
- Relate the connected return cycle to the alternating path.
- Give the edge labels for the full and partial rotations.
- Compare Laurent polynomials and exhibit any exact failure of
  the proposed extremal criterion.

## Outcome
The two involutions and their signed edge labels recover the
Laurent polynomial. The independent rail replay checks 54,485 eligible
representatives through 26 crossings, including 36,497 connected tracks.
Three balanced tracks at 78 and 86 crossings cancel both raw endpoint degrees
while having nonzero Laurent polynomials. Thus a single raw
extreme cannot provide a general proof. The path formula is a
paper argument with exact finite verification.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
