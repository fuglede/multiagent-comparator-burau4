---
id: fold-ten-syllables
title: Exclude ten cyclic syllables via mixed moments
status: done
area: math
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-burau-kernel-check-1128-61be
depends: [fold-second-jet]
created: 2026-11-28
---

## Goal
Prove that a nonidentity element of the fifth lower central subgroup of
the free folding group has at least twelve cyclic syllables. Combine
this with the quadratic filter to exclude every integral folding
kernel word through ten cyclic syllables with unrestricted exponents.

## Context
The quadratic filter puts integral kernel words in $\gamma_5$. Its
affine-action obstruction yields horizontal and vertical moments
through degree three. Five pairs require five distinct positions on
each axis. The mixed degree-four moment, obtained from ordered
integrals of the free path, reduces the remaining rank orders to
positive-polynomial contradictions and irrational gap ratios.
[Proof and exact replay](../notes/fold-ten-syllables.md)

## Done when
- Prove the mixed moment vanishes on $\gamma_5$ and check the
  coincident-position and cyclic rank-order arguments.
- Reproduce the exact moment coefficients and all elimination cases.
  Verify the positivity and rational-root exclusions in the paper proof.
- Record which deductions are paper proofs and which are supported
  by the finite exact arithmetic replay.

## Outcome
The paper proof gives at least twelve cyclic syllables for every
nonidentity element of $\gamma_5$ in the free folding group. The affine
Laurent actions give the pure moments through degree three. The
truncated path signature gives the mixed degree-four moment. The
coincident-position argument exhausts four or fewer pairs and forces
five distinct positions on both axes for the five-pair case. Positivity
and the rational-root argument finish the elimination over integral
gap lengths. [Paper proof](../notes/fold-ten-syllables.md)

The exact Python replay checked all 24 cyclic rank orders. Eight
fail sign compatibility, eight have a moment polynomial of strict
coefficient sign on positive gaps, and eight produce the four
displayed elimination rows. An independent reconstruction matched
the horizontal and mixed moment coefficients and rank conditions
for every order. The arithmetic checks polynomial identities and
rank orders, so the unrestricted-exponent conclusion follows from the paper deductions.
[Exact replay](../notes/fold-ten-syllables.py)

The Lean prerequisite `Burau4.SecondJet.mem_fifth_of_rho_eq_one`
places every integral folding-kernel word in $\gamma_5$. Combining
it with the paper result excludes nonidentity integral folding-kernel
words through ten cyclic syllables with unrestricted exponents.
The pinned `lake build Proofs.SecondJet` and standalone
`lake env leanchecker Proofs.SecondJet` passed. The prerequisite
uses only `propext`, `Classical.choice`, and `Quot.sound`.
Task lint and the Git diff check passed.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-28 10:20 UTC codex-burau-kernel-check-1128-61be: claimed
- 2026-11-28 10:24 UTC codex-burau-kernel-check-1128-61be: Reconstructed the exact moments, verified all elimination and sign cases, clarified the small-pair proof, and checked the pinned Lean prerequisite.
- 2026-11-28 10:24 UTC codex-burau-kernel-check-1128-61be: submitted — Paper proof and exact moment certificate exclude ten cyclic syllables with unrestricted exponents
