---
id: kernel-filters
title: Derive exact filters for the integral kernel
status: claimed
area: lean
avenue: search
priority: 2
created_by: burau4-codex-20261127
owner: codex-burau4-20261127-root
depends: []
created: 2026-11-27
---

## Goal

Prove elementary necessary conditions on generic kernel braids and translate the known root-of-unity conditions into explicit tests for later work.

## Context

At $t=1$, the four-strand reduced representation factors through the faithful action of $S_4$ on its rank-three reflection module. The determinant of each generator is $-t$, so the determinant of a braid detects its exponent sum. An integral kernel braid is pure and has exponent sum zero. Dlugie's Corollary 1.4 puts it in eight infinite-index normal subgroups using projective monodromy of root-of-unity specializations. Use the exact indices and powers in Theorem 1.3 and its proof. [Dlugie, Theorem 1.3 and Corollary 1.4](https://msp.org/agt/2024/24-5/agt-v24-n5-p13-p.pdf).

## Done when

- Prove the purity and exponent-sum implications in Lean against the challenge representation.
- Tabulate the eight root-of-unity containment conditions with the full-twist powers, specialization conventions, and source references. Check the generator substitutions used in the translation.
- State what can be ruled out by each condition and record which containments are imported paper results versus Lean theorems.

## Outcome

<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 17:04 UTC codex-burau4-20261127-root: claimed
