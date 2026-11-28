---
id: fold-reflection-color-count
title: Exclude odd reflection words with a color appearing at most four times
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-hnn-orbit]
created: 2026-11-28
---

## Goal
Exclude half-turn kernel squares from cyclically reduced odd reflection words in which one of the three reflection generators appears at most four times, with unrestricted lengths of the intervening alternating gaps.

## Context
The normalized three-reflection model makes each gap in two colors an element of an infinite dihedral subgroup. Isolating the odd gaps gives a plane stabilizer argument, an asymmetric matrix-entry obstruction, and an exact first-derivative test at `t=-1`. [Proof and replay](../notes/fold-reflection-color-count.md)

## Done when
- Check the color-permutation reduction, the alternating-gap normal form, and the exact plane-line stabilizer.
- Verify the zero-, one-, and two-gap cases. Recompute the first-derivative coefficients for three odd gaps and check the four-occurrence implication.
- Record the paper scope and the external exact coefficient check.

## Outcome
The paper proof excludes every cyclically reduced odd reflection word longer than one if one color appears at most four times. It also excludes all words with at most two odd gaps for a chosen color, with unrestricted color counts. An exact Laurent replay verifies six derivative equations for each of the two parity patterns at three odd gaps. This gives necessary signed exponent equations for general three-crossing words. Those satisfying the equations and the full faithfulness challenge remain open.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created
