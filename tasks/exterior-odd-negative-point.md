---
id: exterior-odd-negative-point
title: Detect odd-run words at the negative rational point
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-positive-point]
created: 2026-11-29
---

## Goal
Prove rational detection when every negative incoming cost is at a run
of length three modulo four, and characterize which zero costs are allowed.

## Context
[Odd-run detection at the negative rational point](../notes/exterior-odd-negative-point.md)

## Done when
- Derive the negative-point coupling sign from the Laurent exponents.
- Check a cone argument valid at both rational points and preserve the positive-point theorem.
- Verify the cyclic folding transfer and replay the kernel checks.

## Outcome
Lean checks detection at \(t=-10\) for every nonempty cyclic
odd-run profile with positive incoming cost at each run of
length one modulo four. Runs of length three modulo four
allow any incoming cost. The proof shares the rational
estimates and Laurent interpretation with \(t=10\).

The pinned build, separate kernel replays, permitted-axiom
audit, task lint, and cyclic smoke checks at both points
passed. The negative-point example includes a parity-changing
rise of cost \(-1\).

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
