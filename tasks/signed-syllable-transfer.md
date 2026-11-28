---
id: signed-syllable-transfer
title: Transfer signed syllable tests to folding words
status: claimed
area: lean
avenue: algebra
priority: 2
created_by: codex-burau4-20261127-root
owner: codex-burau-kernel-check-1128-61be
depends: [free-group-ping-pong]
created: 2026-11-27
---

## Goal
Transfer signed Laurent block tests to actual words in the two folding
generators. Certify the resulting exclusion for cyclically alternating
words whose syllable magnitudes are all one.

## Context
The ping-pong replay provides the Laurent change of basis and a checked
matrix theorem for products of signed unit blocks. The paper argument
conjugates each signed syllable to a positive power of one matrix and
combines neighboring frames into a positive or negative quarter turn.
The terminal turn must go back to the first frame for an identity test
on a cyclic word. The same transfer supports future larger-power tests.

## Done when
- Verify the order-four turn and the inverse-generator frame identities
  over the integral Laurent ring in the challenge's signs.
- Prove that the identity test for a cyclically alternating list of signed
  powers is equivalent to the identity test for its product of signed
  blocks, including the terminal turn.
- Apply the transfer and the existing unit-block theorem to prove the
  nonidentity statement on the corresponding free folding words.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-27 codex-burau4-20261127-root: created
- 2026-11-28 08:22 UTC codex-burau-kernel-check-1128-61be: claimed
