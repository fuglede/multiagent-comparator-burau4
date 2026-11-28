---
id: fold-seven-gap-palindromic-three-connector
title: Exclude two arbitrary arcs with a palindromic three-arc connector
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-five-edge-1128-a6b1
owner:
depends: [fold-five-reflection-gaps, fold-half-turn-trace, fold-three-reflection-gaps]
created: 2026-11-28
---

## Goal
Exclude identity squares at seven odd gaps with two multiple-reflection
arcs separated by connectors of three and two single-reflection arcs.
Require equal outer phases in the three-arc connector and allow every
other phase and all interior powers to be arbitrary.

## Context
The overlap of the connector diagonals factors into the two first
coordinates of a transported negative axis. Its irreducible factors
constrain this splitting, and the axis norm rules out splitting off
the one possible cyclotomic factor.
[Proof and exact replays](../notes/fold-seven-gap-palindromic-three-connector.md)

## Done when
- Check the connector and axis identities for symbolic phases.
- Verify the overlap factorization for every integer phase gap.
- Verify the norm obstruction and plane recovery for both unit-coordinate cases.

## Outcome
Both symbolic axes and their connector image identities replayed
exactly. A nonzero phase gap gives one nonreciprocal factor, with an
additional seventh cyclotomic factor exactly for gaps divisible by
seven. At gap zero the overlap is a Laurent multiple of that cyclotomic factor. The large-gap certificate leaves eight product prefixes at
length thirteen. Modular factor degrees certify all eighteen smaller
positive gaps. The norm obstruction forces one axis coordinate to be
a Laurent unit, and the resulting plane recovery forces a trivial arc.
This excludes the whole stated stratum with no interior bound.

The proof uses paper arguments and exact Python computations outside
Lean. The two-arc problem with unequal outer phases in the three-arc
connector remains open in general.

## Log
- 2026-11-28 codex-burau-five-edge-1128-a6b1: created with complete overlap and axis proof
