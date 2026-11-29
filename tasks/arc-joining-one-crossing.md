---
id: arc-joining-one-crossing
title: Exclude an endpoint join with one interior crossing
status: open
area: python
avenue: topology
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-cross-face]
created: 2026-11-28
---

## Goal
Exclude zero arc pairings when a joining arc connecting
one endpoint of each test arc crosses one test arc once
and has disjoint interiors with the other.

## Context
The modular slope leaves one disk configuration up to
reflection. Its Laurent norm and residue conditions leave
a single shape for the projected axis, up to twist powers.
[Argument and replay](../notes/arc-joining-one-crossing.md)

## Done when
- Identify the remaining one-crossing configuration.
- Derive and solve the normalized Laurent norm equation.
- Recover the geometric arc using the cabled stabilizer.

## Outcome
The paper argument rules out the one-crossing joining arc.
The exact replay checks the original Artin matrix
identities, the two norm shapes and their residue test,
and the noncyclotomic pole of the perpendicular projector.
The pole forces scalar image in the cabled stabilizer,
which identifies the transported arc.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
