---
id: fold-exact-trace-certificate
title: Check exact reflection trace certificates in Lean
status: open
area: lean
avenue: search
priority: 2
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [fold-half-turn-trace]
created: 2026-11-29
---

## Goal
Turn an exact trace equality into a Lean-checkable kernel braid.

## Context
An odd cyclically reduced reflection word of trace one would
give a nontrivial half-turn square.
[Certificate and reproduction](../notes/fold-exact-trace-certificate.md)

## Done when
- Prove shifted coefficient products and the final trace equality sound.
- Check examples as long as the current survivor replays.

## Outcome
Lean checks each coefficient product and derives the kernel braid
from a successful cyclically reduced certificate. Short tests and
two length-53 tests passed. The positive long test is a palindrome
and the nonpalindromic test has a nonconstant trace. The verified
certificate mechanism is ready for an exact witness.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
