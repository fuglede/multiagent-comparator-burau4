---
id: arc-ribbon-models
title: Construct exact Artin representatives of sparse joining ribbons
status: open
area: python
avenue: topology
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-joining-two-crossings]
created: 2026-11-28
---

## Goal
Generate all eligible planar joining ribbons at a fixed crossing count and decide their exact cabled transports.

## Context
[Sparse ribbon enumeration, models, and transports](../notes/arc-ribbon-models.md)

## Done when
- Reproduce the signed-permutation enumeration at small lengths.
- Construct exact Artin representatives from the planar diagrams.
- Resolve all trial cabled transports through twelve joining crossings.

## Outcome
Noncrossing matchings with at most four Dyck peaks give the
necessary diagrams. The exact enumeration agrees with the
signed-permutation calculation through six crossings. The
replay checks the 92 reference covectors through three crossings
directly. Through sixteen crossings it classifies 27,320 placements
and resolves all 738 trial axes. All 232 exact transports give
trivial commutators. These are a paper construction and exact
arithmetic checks.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
