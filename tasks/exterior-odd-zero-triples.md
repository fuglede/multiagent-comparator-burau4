---
id: exterior-odd-zero-triples
title: Detect zero incoming costs in three-interval blocks
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-isolated-negative]
created: 2026-11-29
---

## Goal
Detect zero incoming costs flanked by positive costs of at least two
at the negative rational point, and allow arbitrary cyclic compositions
with the established nonzero-cost blocks.

## Context
[Zero incoming costs in three-interval blocks](../notes/exterior-odd-zero-triples.md)

## Done when
- Verify the sharper normalized coefficients at the negative point.
- Verify cone preservation and strict gain for each triple.
- Compose arbitrary disjoint blocks, transfer to signed syllables, and replay the kernel checks.

## Outcome
Lean verifies detection at \(t=-10\) for every nonempty closed
composition of positive-cost singles, positive–negative pairs,
and disjoint triples with middle cost zero and outer costs at
least two. The verified normalized triple expands the first
coordinate by at least \(27/1000\), against a Laurent scale
of at most \(1/1000\).

The pinned build, three separate kernel replays, allowed-axiom audit,
task lint, and two signed folding checks passed. One check attains
the \((2,0,2)\) cost boundary. The other has eight intervals and
empty-product first-order coordinates at \(t=-1\).

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
