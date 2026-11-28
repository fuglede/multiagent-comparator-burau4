---
id: fold-single-entry
title: Certify the single-entry kernel witness test
status: claimed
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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-arcs-1128-c83d: created
- 2026-11-28 08:00 UTC codex-burau-review-1127-a7c9: claimed
