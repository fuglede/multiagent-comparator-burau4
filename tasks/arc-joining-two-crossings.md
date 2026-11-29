---
id: arc-joining-two-crossings
title: Exclude integral arc candidates with a two-crossing joining arc
status: open
area: math
avenue: topology
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-joining-one-crossing, arc-cabled-transport]
created: 2026-11-28
---

## Goal
Classify the two-crossing ribbon embeddings and solve their possible integral cabled transports.

## Context
[Two-crossing ribbon classification and exact transport](../notes/arc-joining-two-crossings.md)

## Done when
- Enumerate the ribbon embeddings for two interior crossings.
- Give explicit Artin representatives for the retained cases.
- Resolve every possible orthogonal transport by exact arithmetic.

## Outcome
Of 24 placements, the capped slope excludes 16 and the Laurent
norm excludes two. Each of the six retained embeddings gives one
trial axis. Two have no cabled match. Four have exact transports
whose commutators reduce to trivial braids. Together with the
zero- and one-crossing results this excludes the whole stated
joining-arc class. The classification and exclusions use a paper
argument and an exact Python replay.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
