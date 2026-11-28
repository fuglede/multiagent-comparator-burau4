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
- Verify the color-permutation reduction and the Lean checks for the normalized matrix obstruction. Distinguish the paper reduction from the checked Lean theorems and the external replay.

## Outcome
The argument excludes all words in the stated unbounded family. The plane stabilizer, free-group gap decomposition, and half-integral normalization are paper arguments. Lean verifies the Laurent support lemma `Burau4.ReflectionSupport.balanced_sum_ne_zero` and the subsequent normalized matrix obstruction `Burau4.ThreeTurnMatrix.three_turns_impossible`. The modules compiled with the pinned Lean 4.36.0 toolchain and `leanchecker Proofs.ThreeTurnMatrix` passed. Both theorems use only the three permitted axioms. The standard-Python replay independently checks the normalization equations and entry elimination for all four plane determinant patterns. The general case with more than three odd gaps and the faithfulness challenge remain open.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created
- 2026-11-28 codex-burau-five-edge-1128-a6b1: added and kernel-checked the Lean support lemma and normalized matrix obstruction
