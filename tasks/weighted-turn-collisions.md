---
id: weighted-turn-collisions
title: Control weighted turn collisions by the first two coordinates
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [free-group-ping-pong]
created: 2026-11-28
---

## Goal
Extend the weighted Laurent valuation argument to include arbitrary
occurrences of the reset \(QM^2\), higher powers of the first folding
matrix, and positive square turns preceded by sufficient valuation drop.

## Context
[Leading pairs at weighted turn collisions](../notes/weighted-turn-collisions.md)

## Done when
- Check that the indicated normalized matrices retain a nonzero leading pair across collisions.
- Prove that a standalone positive square turn can be paired with the stated preceding factors.
- Record the exact checks and the resulting class of signed folding words.

## Outcome
The paper argument permits arbitrary products of the six basic
weighted operations, including \(QM^2\), and positive square turns
paired with a preceding word in the four specified factors. A
three-factor recovery also permits \(A Q (QM^2)\) including \(A=Q\).
The coefficient replay checks four attained loss bounds, seven recovery
steps, and a mixed product. The polynomial division and composition
lemmas pass Lean's independent kernel checker with the permitted axioms.

## Log
- 2026-11-28 codex-sfj-20261128-burau4-r7m: created
