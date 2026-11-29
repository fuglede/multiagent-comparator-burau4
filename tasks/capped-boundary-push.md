---
id: capped-boundary-push
title: Reduce the integral kernel question to three complementary triple twists
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-even-jet, fold-peripheral-family-pairs]
created: 2026-11-28
---

## Goal
Give an independent free-basis reduction of the integral Burau
kernel and test arbitrary powers in short syllable patterns.

## Context
The even folding subgroup has five explicit Schreier generators.
They can be written using three complementary triple twists and
a braid that centralizes them. Their matrices have a basis with
one changing row per generator.
[Group reduction and matrix replay](../notes/capped-boundary-push.md)

## Done when
- Check the reduction and the free basis in Lean.
- Derive the Laurent matrices and replay exact short patterns.
- Give precise bounds for the paper and computational exclusions.

## Outcome
Lean proves that every integral kernel braid lies in the derived
subgroup of the three twists, verifies their free basis by the
capped Artin action, and gives the equivalent injectivity criterion.
The replay checks the two matrix frames and 192 direct comparisons,
then excludes three-color patterns through eight syllables at all
signed powers. The paper proof excludes every cyclically reduced
kernel pattern through nine syllables and any pattern with a color
appearing fewer than three times. This leaves the injectivity of
the three matrices over all lengths open.
The independent Lean kernel check passed, and all five audited
results use only the permitted axioms.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
