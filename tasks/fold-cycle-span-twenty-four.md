---
id: fold-cycle-span-twenty-four
title: Compute actual turn spans and exclude six-edge cycles below span 24
status: open
area: lean
avenue: algebra
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-third-pairing-path, fold-low-span-cycles]
created: 2026-11-29
---

## Goal

Determine the transverse span of an actual turn from its vertex
label and use it to strengthen the six-edge cycle bound.

## Context

The edge-plane generators are related by a reflection. At the two
Laurent ends, a choice of scaling gives that reflection four entries
of the same degree. This controls alternating diagonal powers.
[Local degree formula and cycle argument](../notes/fold-cycle-span-twenty-four.md)

## Done when

- Certify the alternating plane degree formula in Lean.
- Prove the reduction to actual vertex labels and derive the
  opposite-pair norm equality.
- Verify the strengthened cycle bound and identify its scope.

## Outcome

The transverse span is one plus twice the number of remaining
vertex syllables plus the sum of their absolute exponents.
Lean verifies the Laurent plane degree calculation. A paper
argument applies it to actual labels and uses the opposite
three-edge pairing to prove total span at least 24 on a
six-edge cycle. Four reversals between minimal continuations
are excluded for arbitrary complementary single powers.
The exact replay checks the span and sign calculations.

## Log

- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
