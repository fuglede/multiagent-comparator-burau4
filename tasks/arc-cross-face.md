---
id: arc-cross-face
title: Exclude a face shared by endpoints of different arcs
status: open
area: lean
avenue: topology
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-stabilizer]
created: 2026-11-28
---

## Goal
Exclude a zero pairing when a complementary face of the
pair contains an endpoint of each arc.

## Context
A joining arc in that face can be made the middle standard
arc. Its stabilizer and the outer orthogonality condition
put the transported first axis on an explicit affine line.
[Argument and replay](../notes/arc-cross-face.md)

## Done when
- Prove the Laurent norm restriction on that line.
- Classify the cube-power coordinate with exact coefficients.
- Use the cabled stabilizer to recover the geometric arc.

## Outcome
The Lean lemma checks that the normalized first coordinate
of the affine axis is a power of the Laurent parameter
cubed. The paper argument uses the cabled group and the
three-puncture disk stabilizer to exclude every shared
endpoint face of this type. Exact matrix and finite face
replays accompany the proof.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
