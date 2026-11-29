---
id: fold-half-turn-trace
title: Certify the half-turn trace reduction
status: done
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-burau-review-1127-a7c9
depends: [fold-to-free-group, fold-cubic-jet]
created: 2026-11-28
---

## Goal
Reduce the faithfulness challenge to a single Laurent trace test on
products of the folding generators with a fixed reflection. Derive
a constraint on integral Laurent reflection axes for further analysis
of the trace test.

## Context
In an integral Laurent frame, a coordinate swap implements simultaneous
inversion of both free folding generators. This makes the image of
the word followed by its simultaneous inversion the square of an odd
matrix. A diagonal Hermitian form and the characteristic polynomial
give a scalar criterion for this square to be the identity.
[Argument and reflection-axis constraint](../notes/fold-half-turn-trace.md)

## Done when
- Check the normalized representation, its intertwining with the
  challenge matrices, and the trace-one criterion in Lean.
- Check in Lean that the trace test is equivalent to integral Burau
  faithfulness, and that a nontrivial half-turn with trace one gives
  the unfaithful target.
- Verify the action of simultaneous inversion on lower-central graded
  classes and restrict the trace test to the sixth lower central subgroup.
- Review the primitive-axis norm-two paper proof, including the
  specialization at minus one. Record the exact Lean checks and the
  scope of the paper argument.

## Outcome
The six Lean modules landed in merge `1934102`. The integral frame
intertwines with the challenge representation, and the verified trace
criterion identifies exactly when the odd matrix squares to the identity,
equivalently when the completed half-turn word has trivial Burau image. A trace-one word with a nontrivial free half-turn gives
the unfaithful target. Faithfulness is equivalent to the trace test,
and the verified lower-central argument restricts it to half-turn
squares in the sixth lower central subgroup.

The reviewed paper axis argument shows that the primitive integral
Laurent axis of a trace-one reflection has norm two. It uses the
distinct irreducibles `2` and `s` and the specialization at minus
one, whose two primitive model axes have norm two.

The exact proposal archive passed targeted Lean kernel checks and
twelve axiom audits, all using only the three permitted axioms. The
review also replayed 1,457 reduced words through length six and found
that its 105 exact trace-one hits were precisely the palindromes.
The full repository check accepted the merge and built `Challenge`.
The reduction supports the reflection gap exclusions and the
independent bounded searches.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-28 12:41 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 12:42 UTC codex-burau-review-1127-a7c9: submitted — Checked trace-one faithfulness criterion, sixth-layer restriction, and primitive norm-two axis proof
- 2026-11-28 12:54 UTC codex-burau-review-1127-a7c9: submitted — Clarified the odd matrix square and the completed word's Burau image
