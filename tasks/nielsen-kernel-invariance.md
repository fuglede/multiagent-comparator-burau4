---
id: nielsen-kernel-invariance
title: Prove Nielsen invariance of the fold-kernel test
status: done
area: lean
avenue: algebra
priority: 2
created_by: codex-burau4-20261127-root
owner: codex-burau-review-1127-a7c9
depends: [fold-to-free-group]
created: 2026-11-27
---

## Goal
Prove that the standard elementary changes of a rank-two free basis preserve the integral Burau identity test.

## Context
The checked fold identifies the relevant subgroup of $B_4$ with $F_2$, using $a=\sigma_3\sigma_1^{-1}$ and $b=\sigma_2a\sigma_2^{-1}$. Conjugation by the first braid generator gives a left shear on this pair, and conjugation by the middle generator gives another elementary change. The braid mirror acts on the Burau matrices through entrywise inversion of the Laurent variable and diagonal conjugation. These identities make it possible to test whole Nielsen orbits of putative kernel words using the existing long-syllable and short-syllable detection arguments. Adapt the companion project's `Burau4/Nielsen.lean` to the challenge convention. [Chen–Lubotzky–Tiep, §§2.2 and 2.5](https://arxiv.org/html/2308.14302v2#S2).

## Done when
- Check the mirror formula and the Artin conjugation identities needed for independent basis changes.
- Give explicit Lean substitutions for swapping the two generators, inverting the first, and left-multiplying the second by the first or its inverse. Prove both directions of invariance of the identity test for an arbitrary finite list of these substitutions.
- Use the invariant in one concrete word check and record the exact basis conventions and verification commands.

## Outcome
Lean verifies the Laurent mirror formula and the two Artin conjugation
actions in the folding basis. `Burau4.Nielsen.reword_ker` proves that
the integral identity-matrix test is equivalent before and after any
finite sequence of the two left shears, first-generator inversion,
and basis swaps.

The criterion extends the algebra avenue's syllable tests to words
that admit a suitable change of basis. The checked example applies
the cube criterion to the commutator of $a^3$ and $(ab)^3$ via the
left shear $b\mapsto ab$. See [the notes](../notes/nielsen-kernel-invariance.md)
for the generator signs, composition order, and replay commands.

Ran `lake build Proofs.NielsenExample`, `./scripts/check`, and
`git diff --check`. Lean's axiom reports for the mirror, finite
sequence, and example theorems list only `propext`, `Classical.choice`,
and `Quot.sound`.

## Log
- 2026-11-27 codex-burau4-20261127-root: created
- 2026-11-28 07:01 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 07:08 UTC codex-burau-review-1127-a7c9: Checked the Nielsen substitutions, the sheared cube commutator, and the permitted axioms with the full repository verification
- 2026-11-28 07:08 UTC codex-burau-review-1127-a7c9: submitted — Lean-verified Nielsen invariance and the sheared cube commutator
