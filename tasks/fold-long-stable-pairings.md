---
id: fold-long-stable-pairings
title: Exclude long stable runs with admissible spectral overlaps
status: open
area: math
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-two-pivot-pairing]
created: 2026-11-29
---

## Goal
Control the first-axis pairing across multiple long stable runs.

## Context
The spectral projectors for the stable generator give a product
of exact three-summand overlaps across the pivots.
[Argument and exact replay](../notes/fold-long-stable-pairings.md)

## Done when
- Prove an exclusion for arbitrarily many long stable runs.
- Verify the coefficients at both Laurent ends and replay a
  case where both potential extremes cancel.

## Outcome
The paper argument excludes arbitrary numbers of stable runs with
all magnitudes at least three and pivots avoiding the displayed
local overlap exceptions at either Laurent end. The general
spectral bound passes exact checks at both ends. A five-edge
example cancels at both bounds and has nonzero Laurent pairing.
The replay checks 150 long-run instances, 180 two-sided bounds,
and 25 original Artin pairings.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
