---
id: fold-height-residue-moments
title: Constrain pivot-height residues at one and the sixth root
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-raw-height-moments]
created: 2026-11-29
---

## Goal
Derive residue conditions on pivot heights for a folding
word in the integral kernel.

## Context
The stable generator becomes a monomial matrix at one
and at a primitive sixth root. Its diagonal derivatives
complement the checked first four raw height moments.
[Residue conditions and exact replay](../notes/fold-height-residue-moments.md)

## Done when
- Prove the two residue conditions and their implications
  for small height sets.
- Replay both specializations and a fixture at the first
  possible nonzero support span.

## Outcome
Lean checks both parity totals through the action of the
parity cover. The paper proof combines this with the sixth-root
calculation to add the factors `z+1` and `z²+z+1` to
the pivot-height polynomial. A kernel word has zero total
exponent at every height if its height span is at most six
or if it has five distinct heights of both parities. The replay
checks both derivative formulas and a width-seven fixture with
nonidentity original Artin matrix. It also tests the first
possible nonsymmetric height data of a half-turn.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
