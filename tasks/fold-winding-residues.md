---
id: fold-winding-residues
title: Detect lattice winding moments in the folding kernel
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
Constrain the two-dimensional winding distribution of an
integral folding kernel word through exact specializations.

## Context
The commutator is scalar plus a rank-one term in the normalized
Laurent frame. At one and a primitive sixth root its derivative
detects weighted sums of conjugated axis projectors.
[Proof and exact replay](../notes/fold-winding-residues.md)

## Done when
- Verify the integral commutator formula in Lean.
- Derive the two-dimensional residue and mixed moment conditions.
- Check both derivative formulas and the shear calculation using
  the original Artin convention.

## Outcome
Lean checks the normalized commutator identity over the full
integral Laurent ring. The module passed kernel replay and uses
only `propext`, `Classical.choice`, and `Quot.sound`.

The paper calculation gives all four winding residue totals
modulo two and all nine modulo three, together with all
mixed moments through total degree two. For half-turns it gives
two additional centered cubic tests. The original Artin replay
checks 215 words.

For a half-turn whose winding cells are distinct modulo six,
the residue and quadratic moment conditions force the winding
to vanish or have at least eight supporting cells.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
