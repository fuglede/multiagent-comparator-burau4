---
id: fold-seven-gap-three-two-unit-axis
title: Exclude unit axis coordinates for the seven-gap three/two split
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-seven-gap-palindromic-three-connector, fold-three-reflection-gaps]
created: 2026-11-28
---

## Goal
For two arbitrary arcs at seven odd gaps separated by three and two
simple arcs, exclude an identity square whenever one of the two
transported first axis coordinates is a Laurent unit. Allow all phases
and interior words to vary without a bound.

## Context
A unit coordinate makes the complement norm a Laurent norm with
at most two possible factor orientations. A pole fixes the orientation
and the monomial factor. The resulting connector projection has a
trivial projective stabilizer in the vertex group.
[Proof and exact replays](../notes/fold-seven-gap-three-two-unit-axis.md)

## Done when
- Verify the symbolic axis and connector identities for arbitrary phases.
- Reproduce the large-gap norm prefix split and the six finite irreducibility checks.
- Verify the pole inequality and the vertex-group projective stabilizer.

## Outcome
The norm split controls every phase difference. Six modular
certificates cover positive differences two through seven, and
length-five product prefixes cover all larger differences. The pole
forces an explicit axis, and the projective stabilizer then forces
one arbitrary arc to be trivial. Reversing the connectors treats
the other unit coordinate. This excludes either unit coordinate with
no bound on the phases or arc lengths.

The proof and all Python controls passed using exact arithmetic outside
Lean. The case where both axis coordinates are nonunits remains open
in the general three/two split.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created with all-phase unit-coordinate proof and replay
