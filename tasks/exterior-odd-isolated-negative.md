---
id: exterior-odd-isolated-negative
title: Detect isolated negative incoming costs
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-negative-point]
created: 2026-11-29
---

## Goal
Handle isolated negative costs of either coupling sign by composing each
one with its preceding positive-cost interval.

## Context
[Isolated negative incoming costs](../notes/exterior-odd-isolated-negative.md)

## Done when
- Check the absolute-coordinate bounds for both rational points.
- Prove strict expansion for every positive interval and each indicated pair.
- Verify the cyclic transfer and replay the independent kernel checks.

## Outcome
Lean checks every nonempty closed list of positive-cost singles and
positive–negative pairs at both \(t=10\) and \(t=-10\).
The first step of a pair gives a lower bound on the second coordinate,
so the magnitude of the next coupling gives strict growth even when
the signs vary. The certified product transfers to cyclic folding words.

The pinned build, separate kernel replays, allowed-axiom audit, task
lint, and eight-interval cyclic smoke checks at both points passed.
The smoke word has four parity-changing rises of cost \(-2\) and
empty-product first-order coordinates at \(t=-1\).

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
