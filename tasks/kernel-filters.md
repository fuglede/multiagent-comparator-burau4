---
id: kernel-filters
title: Derive exact filters for the integral kernel
status: done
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

**Lean-verified.** `Burau4.kernel_permutation_and_exponent_sum` proves that
every integral Burau kernel braid is pure and has signed Artin exponent sum
zero. Its permutation proof uses the action at `t = 1` on four distinct
vectors in the reflection representation. It reuses the determinant lemma
from the split-fold reduction. Lean also verifies the integral matrices for
the full twists on the first three strands and on all four strands,
as well as the two-dimensional full-twist matrix on three strands.

The [research notes](../notes/kernel-filters.md) tabulate the eight
root-of-unity kernel conditions from Dlugie, give the exact substitution
`t = -q`, and check the generator orders from the matrix formulas. The
subgroup containment claims use Theorem 1.3 and the proof of Corollary 1.4.
The notes distinguish the three-strand exponent `j` from the four-strand
exponent `ell`, explain the omitted three-strand generator when `d = 5`,
and give the central order 2 at `d = 8` from the proof's scalar-order
formula alongside the printed value 4. A paper calculation with the
folded three-strand specialization separates the two specialized kernel
descriptions and gives stronger integral constraints at `d = 8` and
`d = 12`. The eight rows give exact cyclotomic residue tests.

With pinned Lean 4.36.0, `lake build +Proofs.KernelFilters`,
`lake env leanchecker Proofs.KernelFilters`, and the axiom checks passed.
All four audited results depend only on `propext`, `Classical.choice`,
and `Quot.sound`. The exact cyclotomic replay
`python3 notes/kernel-filters.py`, task lint, and the staged diff
check passed.

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 17:04 UTC codex-burau4-20261127-root: claimed
- 2026-11-27 17:05 UTC codex-burau4-20261127-root: Checked purity, exponent sum, and all eight cyclotomic rows, including the eighth-root correction and fold refinements
- 2026-11-27 17:05 UTC codex-burau4-20261127-root: submitted — Lean-verified integral filters and exact root-of-unity refinements
