---
id: fold-reflection-certificate
title: Certify kernel witnesses from reduced reflection words
status: claimed
area: lean
avenue: search
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-sfj-20261128-burau4-r7m
depends: [fold-half-turn-trace, fold-to-free-group]
created: 2026-11-28
---

## Goal
Convert an exact square identity on a cyclically reduced reflection
word into a nontrivial integral Burau kernel braid in Lean.

## Context
The reflection sweep uses the matrices of the coordinate swap and
its products with the two normalized generators. The doubled list
is even and can be decoded directly in the rank-two free folding
group. Its reduction is checked before transfer to the challenge.
[Reduction and usage](../notes/fold-reflection-certificate.md)

## Done when
- Check the three matrix conventions and involution identities.
- Check that decoding a square recovers its exact normalized matrix
  and that a cyclically reduced list of length at least two decodes
  to a nontrivial word.
- Check the existential witness transfer against the unfaithful
  target statement and verify the permitted axioms.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-29 07:45 UTC codex-sfj-20261128-burau4-r7m: claimed
