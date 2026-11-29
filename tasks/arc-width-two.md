---
id: arc-width-two
title: Exclude one-zero arc tracks with a width-two end band
status: open
area: math
avenue: search
priority: 2
created_by: codex-burau-arcs-1128-c83d
owner:
depends: [arc-pair-search]
created: 2026-11-28
---

## Goal

Prove all-level nonvanishing for the normalized four-strand arc pairs whose train track has exactly one zero among the three connector weights and an end band of width two.

## Context

The exact arc replay excludes connected tracks with at least two zero connector weights. For a track with exactly one zero connector, odd-lane returns reduce to a full rotation on one side and a rotation fixing symmetric end bands on the other. A width-two band in the original lane indices gives two fixed points in the scaled odd lanes and one sign reversal along the arc at \(t=-1\). A specialized zero would force those fixed points to be opposite in the return cycle. A modular displacement calculation constrains the two rotation shifts. [Fullarton–Shadrach v2, §§3–4](https://arxiv.org/pdf/1610.04648v2#page=8)

The argument and exact check commands accompany this proposal. [Proof and replay notes](../notes/arc-width-two.md)

## Done when

- Derive both width-two return maps and show that cancellation at \(t=-1\) forces the fixed points to be separated by half the connected cycle.
- Prove the shift restriction and test the resulting weight lines against the unsimplified endpoint inequalities. For every eligible line, compute its full Laurent polynomial and show it is nonzero.
- Reproduce the arithmetic return-map calculation and compare both width-two cases with the exact lane evaluator. Record exhaustive and sampled bounds separately.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log

- 2026-11-28 codex-burau-arcs-1128-c83d: created
