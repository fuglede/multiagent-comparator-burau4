---
id: fold-three-reflection-gaps
title: Exclude arbitrary three-gap odd reflection words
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
Exclude integral Burau kernel squares from odd cyclically reduced reflection words when the number of odd gaps between occurrences of some color is at most three, with unrestricted total color counts and gap lengths.

## Context
The plane stabilizer makes each crossing have nonzero off-diagonal entries. A half-integral diagonal change of frame sets all three line characters to one after extending the Laurent variable. Self-adjointness aligns the support centers and forces an uncancellable term of greater degree. [Proof and replay](../notes/fold-three-reflection-gaps.md)

## Done when
- Check the plane stabilizer, gap decomposition, and the half-integral normalization.
- Check the three cyclic diagonal equations, the two off-diagonal equations, and the leading degree obstruction. Reproduce the symbolic matrix multiplication for all determinant patterns.
- Verify the color-permutation reduction and record the distinction between the paper exclusion and the exact external replay.

## Outcome
The paper proof excludes all words in the stated unbounded family by the leading degree of the remaining product term. The standard-Python replay checks the normalization and entry elimination for all four plane determinant patterns. The general case with more than three odd gaps and the faithfulness challenge remain open.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created
