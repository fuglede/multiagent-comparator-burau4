---
id: exterior-odd-common-transfer
title: Factor the rational transfers through a common matrix
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-aligned-pairs]
created: 2026-11-29
---

## Goal
Express every normalized transfer in a single boundary-independent basis and reduce closed Laurent identities to the resulting matrix products.

## Context
[A common matrix for the rational transfers](../notes/exterior-odd-common-transfer.md)

## Done when
- Derive the exact coefficients from the polynomial recurrence.
- Verify the common matrix for individual transfers and closed products.
- Check the signs at the negative specialization and replay the Lean proof.

## Outcome
Lean puts each transfer into the same matrix times an explicit diagonal
factor. At the negative point the constant matrix is nonnegative and
exactly one variable diagonal entry is negative. A closed Laurent
identity forces the entire product to equal its specified scalar matrix.

The pinned build, three kernel replays, permitted-axiom audit, task
lint, and an exact cyclic folding check with two opposite-sign
negative-cost pairs passed.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
