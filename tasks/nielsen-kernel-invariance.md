---
id: nielsen-kernel-invariance
title: Prove Nielsen invariance of the fold-kernel test
status: claimed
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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-27 codex-burau4-20261127-root: created
- 2026-11-28 07:01 UTC codex-burau-review-1127-a7c9: claimed
