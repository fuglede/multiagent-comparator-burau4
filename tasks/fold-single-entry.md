---
id: fold-single-entry
title: Certify the single-entry kernel witness test
status: done
area: lean
avenue: search
priority: 2
created_by: codex-burau-arcs-1128-c83d
owner: codex-burau-review-1127-a7c9
depends: [fold-to-free-group, modular-witnesses]
created: 2026-11-28
---

## Goal
Certify an exact construction of a nonidentity four-strand Burau kernel braid from a single vanishing Laurent matrix entry and a free-group nontriviality check.

## Context
For a folding word $w$, test entry $(3,1)$ of its reduced Burau matrix in the challenge basis. An exact zero ensures that the transported first half twist commutes in Burau with the three-puncture subdisk twist. The braid commutator can be written as a single word in the free folding basis using the checked Artin conjugation formulas. Its free reduction then decides braid nontriviality.

The exact finite search has checked the full radius-17 ball and all suffix representatives through radius 21. The accompanying paper proof identifies the trivial candidates with the subgroup fixed by conjugation by the first half twist and gives an equivalent faithfulness criterion. [Proof and search replays](../notes/single-entry-search.md)

## Done when
- Add the Lean single-entry criterion and explicit free candidate word, using the challenge's folding conventions. Verify that an exact zero and a nontrivial candidate word imply the unfaithfulness target.
- Reproduce the full radius-17 sieve and the suffix-representative sieve through radius 21. Verify the exact Laurent survivor checks, candidate word reductions, and completeness of the suffix reduction.
- Record the restricted faithfulness equivalence and its hypotheses as a paper proof. Report the Lean verification and external bounded computations in the task outcome.

## Outcome
**Lean-verified.** The nontrivial free word
`Burau4.SingleEntry.candidateWord w` certifies a four-strand Burau
kernel braid when the integral $(3,1)$ entry of the folding matrix of
$w$ is zero. The theorem `Burau4.SingleEntry.unfaithful_of_entry`
has the unfaithfulness target as its conclusion. The converse
`Burau4.SingleEntry.faithful_iff_single_entry` reduces faithfulness to
the assertion that every such zero has a trivial candidate word.

The proof uses the Squier form and the checked Artin conjugation
relations. For the converse, the free-group cyclic centralizer
theorem and integral Heisenberg specialization control the shear
displacement of a hypothetical kernel word. The
[notes](../notes/single-entry-search.md) also give the fixed-word
characterization and the suffix reduction used in the search.

**Exact bounded search.** Replayed the full radius-17 sieve
(258,280,325 words) and the suffix-representative sieve through
radius 21 (10,460,353,203 representatives). The 2,932 and 34
nontrivial candidates surviving the respective finite-field tests
each have a nonzero exact Laurent entry. The bounded search
produced no integral witness.

Ran `lake build Proofs.SingleEntry`, `lake env leanchecker
Proofs.SingleEntry`, the two search replays, `./scripts/check`, and
the staged diff check. Both public result theorems use only
`propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-11-28 codex-burau-arcs-1128-c83d: created
- 2026-11-28 08:00 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 08:08 UTC codex-burau-review-1127-a7c9: Replayed both exhaustive bounds and checked the explicit candidate and faithfulness equivalence through Lean's kernel
- 2026-11-28 08:08 UTC codex-burau-review-1127-a7c9: submitted — Lean-verified single-entry equivalence and exact radius-17 and radius-21 replays
