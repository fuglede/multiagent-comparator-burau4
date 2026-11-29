---
id: exterior-odd-aligned-pairs
title: Certify consecutive intervals with matching coupling signs
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-nonpositive-suffix]
created: 2026-11-29
---

## Goal
Restore the symmetric cone after a positive cost and a negative cost followed by a matching coupling sign.

## Context
[Consecutive intervals with matching coupling signs](../notes/exterior-odd-aligned-pairs.md)

## Done when
- Show that the third transfer preserves the cone and gives strict growth.
- Compose two blocks and verify the rotation to a cyclic folding word.
- Check the opposite-sign cancellation and audit the proof axioms.

## Outcome
Lean proves a reusable block with a positive cost, a negative cost, and
a third coupling of the same sign as the second. This permits equal
consecutive negative costs in the interior of a certified product. A
separate exact Lean calculation exhibits an opposite-sign equal pair
whose block sends a cone input to a vector with zero first coordinate.

The pinned builds and kernel replays, permitted-axiom audit, cyclic
folding checks at both rational points, and task lint passed.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
