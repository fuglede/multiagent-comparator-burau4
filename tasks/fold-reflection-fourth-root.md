---
id: fold-reflection-fourth-root
title: Certify an affine fourth-root screen for reflection squares
status: open
area: lean
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-half-turn-trace]
created: 2026-11-29
---

## Goal
Derive a necessary exact test on an odd reflection list at the
fourth root of unity and certify specialization in Lean.

## Context
The normalized form degenerates at \(t=i\). The two-dimensional
linear block and the bottom row compose as a Gaussian affine pair.
[Fourth-root specialization](../notes/fold-reflection-fourth-root.md)

## Done when
- Check the matrix specialization and multiplication in Lean.
- Explain how the linear part and translation affect the odd square.
- Replay against both normalized Laurent and original Artin products.

## Outcome
The specialized affine square gives an additional necessary screen.
The real part of the trace derivative is the negative squared norm
of the normalized translation of that square when the trace at
the root is one. The exact replay checks 906 short words, every
split, and their original Artin squares. Two length-39 examples
pass earlier moment and residue screens and fail this one.
The derivative identity and the height formula are paper deductions.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
