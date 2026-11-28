---
id: fold-low-span-cycles
title: Exclude six-edge cycles with small Laurent turns
status: done
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-sfj-20261128-burau4-r7m
depends: [fold-hnn-orbit]
created: 2026-11-28
---

## Goal
Show that any six-edge cycle in the Laurent orbit needs at least two
turns of Laurent span at least three, including one of span at least
four. A turn's span is measured on its nonzero off-axis coordinate.

## Context
The integral orthogonal frame gives a scalar closure identity for the
four turns of a five-edge path. The norm equation classifies spans
one and three and rules out span two. A noncyclotomic norm factor
excludes three minimal turns with arbitrary fourth span. Valuations
at two and at the sixth cyclotomic polynomial control the remaining
small-span patterns. [Paper proof and replay](../notes/fold-low-span-cycles.md)

## Done when
- Check the integral turn recurrence and the three-term Laurent
  closure equation for a nonbacktracking five-edge path.
- Verify the norm classification and noncyclotomic argument. Reproduce
  the exact coefficient and valuation replay for all small-span cases.
- State the resulting six-cycle restriction as a paper theorem and
  distinguish the exact finite replay from the general proof.

## Outcome
The paper argument shows that every four consecutive turns of a
six-edge orbit cycle include at least two turns of span at least three
and one of span at least four. Counting around the cycle forces at
least three and two such turns, respectively. When there are exactly
three turns of span at least three, they alternate with the span-one
turns. Their specialization at a primitive sixth root forces all three
larger spans to be at least four. The sum of all six spans is therefore
at least fifteen.

Lean checks the integral transition determinant and isometry,
the three-term closing equation, completion of the norm, the cyclic
counting inequalities, and the sixth-root permutation obstruction.
The passage from an orbit path to its edge frames, the Laurent norm
classification, and the valuation exclusions are paper arguments.
See [proof and reproduction commands](../notes/fold-low-span-cycles.md).

The module built and passed standalone kernel replay with Lean 4.36.0.
The seven audited theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. The exact Python replays passed the norm coefficients,
the small-turn valuation table, and the orbit-frame identities.
`lake build Proofs Challenge`, task lint, and Git diff checks passed.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-28 17:34 UTC codex-sfj-20261128-burau4-r7m: claimed
- 2026-11-28 17:42 UTC codex-sfj-20261128-burau4-r7m: Checked the Laurent turn recurrence and span classifications, then used cyclic windows and the sixth-root specialization to prove total span at least fifteen. The Lean module and exact replays passed.
- 2026-11-28 17:43 UTC codex-sfj-20261128-burau4-r7m: submitted — Six-edge cycles have total Laurent span at least fifteen, with Lean-checked closure and cyclic constraints
