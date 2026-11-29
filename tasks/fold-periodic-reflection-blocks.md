---
id: fold-periodic-reflection-blocks
title: Solve the odd reflection test for products of up to four periodic blocks
status: open
area: python
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-odd-reflection-sweep, fold-peripheral-family-pairs]
created: 2026-11-28
---

## Goal
Test arbitrary signed powers of two- and three-color periodic blocks
for a nontrivial integral reflection square. Allow one additional
reflection and up to four variable blocks.

## Context
Each of these short blocks has monomial eigenvalues, so products
admit an exact affine Laurent expansion. The degree-collision
solver can cover unbounded integer parameters by computing solution
lattices. [Argument and exact replay](../notes/fold-periodic-reflection-blocks.md)

## Done when
- Check the annihilating polynomials and signed power expansions.
- Solve each template's trace-one equation over the integers.
- Compare the solution lattices to the free product and check any
  nontrivial witness in the original Artin matrices.

## Outcome
The exact calculation covers 3,461 parity and color templates and
found 5,142 maximal solution lattices. All 19,478 finite samples
in the faithful free product action cyclically reduce to one
reflection. The Vandermonde argument extends this check over each
entire lattice, excluding any nonidentity square in this scope.

The initial scratch run used the peripheral solver's degree
residue assumption outside its original scope. The general solver
uses the gcd of the current slope differences, and every result
above was recomputed with that rule. It passed 192 direct matrix
and derivative checks, 925 bounded lattice comparisons, the
five residue regression fixtures, and the 8,125 comparisons from
the existing peripheral application. The family exclusion is an
exact computation supported by the paper argument.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
