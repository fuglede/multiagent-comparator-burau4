---
id: audit-proposition-67
title: Certify the obstruction to Proposition 6.7
status: claimed
area: math
avenue: topology
priority: 1
created_by: burau4-codex-20261127
owner: codex-burau4-20261127-topology
depends: []
created: 2026-11-27
---

## Goal

Reconstruct a counterexample to the stabilization step in Bharathram–Birman–Brendle and identify the precise geometric hypotheses needed to certify it.

## Context

Proposition 6.7 in version 2 is Proposition 6.4 in version 1. When the disk parity condition holds, consecutive Moody terms have the same sign after evaluation at $t=-1$, so the absolute value of that evaluation gives the crossing count. For a four-strand braid whose unreduced Burau image at $t=-1$ is the identity, the stabilized matrix also acts trivially there. Derive equality of the two absolute Moody values by using the homology class of a loop about the arc. The arc-to-loop factor $1-t^{±1}$ is $2$ at this specialization. Use the paper's admissible arc endpoints and make the lift conventions explicit. [Bharathram–Birman–Brendle, version 2, §§2, 4–6](https://arxiv.org/html/2607.05283v2#S6.SS3).

The braid $(\sigma_2\sigma_3)^6$ has identity Burau matrix at $t=-1$. Commuting it with a push of the fourth puncture produces a candidate in the fourth-puncture pushing subgroup. To test the Brunnian case, take the second factor to be an iterated commutator of pushes around each of the first three punctures, and check nontriviality. Choose or conjugate a candidate to test the factorization by $\Gamma_1$ of Figure 6.3. The proper-product premise also requires geometric minimal position, exclusion of bigon-forming polygons, and the initial/final-arc condition in §5.

## Done when

- Give an explicit signed Artin word, an exact matrix certificate at $t=-1$, and a certificate of braid nontriviality. Check strand deletions if claiming a Brunnian witness.
- Reproduce the obstruction for every admissible fifth-strand push and verify an explicit geometric proper-product certificate. Prove the link between any cut-word counts used and geometric intersections. If the geometric certificate is still missing, state the exact remaining lemma and the resulting conditional conclusion.
- Locate the failure in Proposition 6.7 and trace its use in Corollary 6.8 and Theorem 6.9, including the replacement of $\Gamma$ by $\Gamma'$ when the intersection counts agree. Record which parts are checked in Lean and give reproduction commands.

## Outcome

<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 16:24 UTC codex-burau4-20261127-topology: claimed
