---
id: exterior-odd-jet-constraints
title: Verify and extend the odd-run first-derivative constraints
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [exterior-odd-unit-jets, exterior-odd-infinity-varying]
created: 2026-11-29
---

## Goal
Connect the odd-run first-order coordinates to the Laurent representation.
Extend the alternating-parity constraints to arbitrary lengths.

## Context
[First-order constraints for odd negative runs](../notes/exterior-odd-jet-constraints.md)

## Done when
- Verify the matrix specialization and its composition for every odd run.
- Derive the three additive necessary conditions for a list of pairs.
- Transfer the certified criteria to cyclic signed folding words and replay the kernel checks.

## Outcome
Lean verifies that the Laurent representation forces all six first-order
coordinates to equal the empty product coordinates in a kernel word.
The certified test covers uniform run parity at arbitrary positive
magnitudes. For alternating parity, three additive constraints extend
the four-interval calculation to arbitrary lists of four-interval blocks.
They exclude every such nonempty list with each even-to-odd magnitude
drop at most two.

The pinned build, both independent kernel replays, allowed-axiom audit,
task lint, and two cyclic folding checks passed. The mixed-parity check
has eight intervals and a nonzero upper count after the constant and
scalar coordinates vanish.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
