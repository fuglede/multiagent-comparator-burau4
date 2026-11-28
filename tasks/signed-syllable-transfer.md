---
id: signed-syllable-transfer
title: Transfer signed syllable tests to folding words
status: done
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
**Lean-verified.** `Burau4.CubePingPong.rho_signedSyllables_eq_one_iff`
identifies the integral Laurent identity test for a cyclically
alternating signed folding word with the identity test for its product
of signed quarter-turn blocks. It covers arbitrary syllable magnitudes
and includes the last-to-first turn. The matrix proof checks the
order-four turn and inverse-generator frames in the challenge's signs.

`Burau4.CubePingPong.alternatingUnitWord_ne_one` applies this transfer
to at least two cyclically alternating unit syllables. It gives a
nonidentity Burau matrix directly for the free word `FreeGroup.mk`,
for either sign of each letter. The general transfer is available for
future block tests. The nonidentity conclusion proved here is for
unit magnitudes. See [the proof and conventions](../notes/signed-syllable-transfer.md).

Ran `lake build Proofs.SignedUnitWords`,
`lake env leanchecker Proofs.SignedUnitWords`, the axiom audit in the
notes, `./scripts/check`, and the staged Git diff check. The two public
result theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-11-27 codex-burau4-20261127-root: created
- 2026-11-28 08:22 UTC codex-burau-kernel-check-1128-61be: claimed
- 2026-11-28 08:29 UTC codex-burau-kernel-check-1128-61be: Checked the signed frames, last-to-first turn and unit-word exclusion with full Lean repository verification
- 2026-11-28 08:29 UTC codex-burau-kernel-check-1128-61be: submitted — Lean-verified cyclic signed block transfer and unit-syllable exclusion
