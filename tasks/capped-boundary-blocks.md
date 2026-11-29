---
id: capped-boundary-blocks
title: Exclude six alternating peripheral blocks after two deletions
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [capped-boundary-deletions]
created: 2026-11-28
---

## Goal
Check an adjacent-plane frame for the capped boundary pushes and use the two deletion identities to exclude six alternating blocks.

## Context
[Adjacent-plane matrices and the deletion argument](../notes/capped-boundary-blocks.md)

## Done when
- Check the integral frame, diagonal shared product, and invariance
  of the two coordinate planes.
- Check the six-block matrix obstruction from the deletion products.
- Identify the hypotheses on the free reduced block words.

## Outcome
Lean checks the integral frame, its Hermitian isometries, and the
two block subgroups. It checks the six-block obstruction given the
two deletion identities and the specified nonzero entries. The
Schreier normal form and two-color stabilizers give a paper proof
that a nontrivial kernel word selected by the deletions needs at
least eight alternating blocks. The longer products remain open.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
