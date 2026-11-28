---
id: fold-four-reflection-gaps
title: Exclude all four-gap odd reflection words
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-hnn-orbit, fold-half-turn-trace]
created: 2026-11-28
---

## Goal
Exclude every odd reflection involution with four odd gaps around
any color, with unrestricted arc lengths and occurrences. Derive a
normalization usable with any even number of odd gaps.

## Context
The half-turn criterion reduces faithfulness to the absence of
nontrivial trace-one odd reflection words. First-order specialization
gives integral line normalization for even gap counts. At four gaps,
rank-one minors force endpoint cancellation in opposite rotations.
The opposite rank-one identities then force cancellations at
incompatible ends of the Laurent support.
[Paper proof and exact replay](../notes/fold-four-reflection-gaps.md)

## Done when
- Check the plane stabilizer, integral line normalization, and
  highest and lowest degrees of the turn entries.
- Check the opposite rank-one identities, the support interval
  comparisons, and the two cancellation cases that prove the
  complete four-gap exclusion.
- Verify the Lean first-order lemma and replay the exact controls.
  Distinguish the paper exclusion from the checked Lean lemma.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
