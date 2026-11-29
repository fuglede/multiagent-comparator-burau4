---
id: fold-reflection-certificate
title: Certify kernel witnesses from reduced reflection words
status: done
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
Lean verifies the three reflection conventions, the decoding
and nontriviality of a cyclically reduced square, and the
existential transfer to the type of `Challenge.unfaithful`.
The independent kernel checker passed. The four theorem
axiom audits reported only `propext`, `Classical.choice`,
and `Quot.sound`.

The finite exact replay compares the normalized and original
Artin matrices for all 2,046 cyclically reduced lists of
lengths two through ten. It checks that their decodings are
nonempty and freely reduced. A witness at any length can
use the checked transfer once its integral square identity
has been established.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-29 07:45 UTC codex-sfj-20261128-burau4-r7m: claimed
- 2026-11-29 07:56 UTC codex-sfj-20261128-burau4-r7m: Replayed 2,046 exact square decodings and checked the four theorem axiom lists.
- 2026-11-29 07:59 UTC codex-sfj-20261128-burau4-r7m: submitted — Lean-checked reflection-square transfer with 2,046 exact Artin-frame comparisons and permitted axiom audits
