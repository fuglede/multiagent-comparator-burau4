---
id: fold-twelve-gamma-six
title: Exclude twelve-syllable kernel words in the sixth lower central subgroup
status: open
area: math
avenue: algebra
priority: 2
created_by: codex-burau-weighted-1128-83a0
owner:
depends: [fold-ten-syllables, fold-cubic-jet, nielsen-kernel-invariance]
created: 2026-11-28
---

## Goal
Exclude nonidentity integral folding-kernel words with twelve cyclic
syllables and zero class in $\gamma_5/\gamma_6$. The twelve-syllable
cases with a nonzero degree-five class are a separate problem.

## Context
The ten-syllable task shows the first possible kernel word has at
least twelve cyclic syllables. The quadratic and cubic filters place
it in $\gamma_5$ and constrain its class in $\gamma_5/\gamma_6$.
Repeated-height cases can be excluded for arbitrary such kernel words.
For the zero-class case, constant barycentric weights and mixed moments
reduce the rank calculation to one pair. Endpoint weight ratios then
force central symmetry, and an exact Laurent trace calculation detects
every resulting half-turn word. [Argument and replay](../notes/fold-twelve-gamma-six.md)

## Done when
- Check the two-, three-, and five-height exclusions with the exact
  degree-five conventions from the quadratic projection.
- Verify the finite rank exclusions and the remaining rank pair for
  constant barycentric weights. Check the endpoint ratio argument,
  including both directions of the strict inequalities.
- Verify the integral Laurent trace on the resulting half-turn family
  with unbounded exponents and check an explicit twelve-syllable
  word in $\gamma_6$ against the classification.
- Record the distinction between the landed Lean prerequisites, the
  paper deductions, and the exact arithmetic certificates.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-weighted-1128-83a0: created
