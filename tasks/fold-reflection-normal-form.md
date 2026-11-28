---
id: fold-reflection-normal-form
title: Reduce faithfulness to cyclic odd reflection squares
status: open
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner:
depends: [fold-reflection-certificate, fold-half-turn-trace]
created: 2026-11-28
---

## Goal
Check an unrestricted equivalence between integral Burau faithfulness
and the absence of identity matrix squares for cyclically reduced odd
reflection words of length at least three.

## Context
The half-turn trace criterion provides an odd element whose abstract
square is nontrivial whenever faithfulness fails. Represent it in the
order-two semidirect extension of the folding group and reduce it
cyclically. The existing reflection certificate supplies the reverse
implication. [Proof outline](../notes/fold-reflection-normal-form.md)

## Done when
- Check the parity representation and cyclic reduction in Lean.
- Prove the faithfulness equivalence and audit its axioms.
- Reproduce the proof on the pinned toolchain in review.

## Outcome
`Burau4.ReflectionWords.faithful_iff_cyclic_odd_reflection_square`
proves both directions in Lean. The proof extends the matrix map to
the parity semidirect product, then minimizes an odd representing
list within its conjugacy class. Its criterion covers every length,
color count, and gap count. It connects any full cyclic exclusion or
verified square certificate to the respective challenge target.

The pinned Lean elaborator and `leanchecker` accepted the theorem.
The axiom audit returned `propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
