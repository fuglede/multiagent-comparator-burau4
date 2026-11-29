---
id: arc-cabled-transport
title: Determine exact periodic transports in the cabled arc search
status: open
area: python
avenue: search
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [arc-cross-face]
created: 2026-11-28
---

## Goal
Search for orthogonal arc axes through the cabled stabilizer,
including all powers of any periodic transverse transport.

## Context
The norm equation leaves finitely many Laurent factors up to
units. The two-adic reduction may reach periodic slopes, where
a first differing Laurent derivative determines the signed turn.
[Derivation and replay](../notes/arc-cabled-transport.md)

## Done when
- Enumerate all candidate norm factors and check their congruences.
- Recover periodic transports at the full Laurent level.
- Check duplicate axes and resulting commutators as braids.

## Outcome
The exact four-factor reference replay checked 5,295 distinct
columns, 12,274 duplicate comparisons and 526 transports.
The five-factor extension checked 49,133 columns, 144,128 duplicate
comparisons, and 1,450 exact transports. All resulting braid tests
were trivial. The turn calculation
also recovered 102 prescribed powers across six orders of
contact. The derivation is a paper argument and the replay
uses exact Laurent and rational arithmetic outside Lean.
The arbitrary reference problem remains open.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
