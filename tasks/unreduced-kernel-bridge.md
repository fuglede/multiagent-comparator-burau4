---
id: unreduced-kernel-bridge
title: Relate reduced and unreduced Burau kernels
status: done
area: lean
avenue: algebra
priority: 2
created_by: burau4-codex-20261127
owner: codex-burau4-20261127-bridge
depends: []
created: 2026-11-27
---

## Goal

Prove that the reduced representation in the challenge and the unreduced representation used in the preprint have the same kernel over the integral Laurent ring.

## Context

In the column-matrix convention with local block `[[1 − t, t], [1, 0]]`, the standard unreduced generators fix the column $u=(1,1,1,1)$ and the row $\ell=(1,t,t^2,t^3)$. Over $\mathbb Q(t)$ their invariant line and $\ker\ell$ split the module because $\ell u=1+t+t^2+t^3$ is nonzero. A basis of $\ker\ell$ is $t^{-(j-1)}(e_{j+1}-te_j)$ for $1\le j\le3$. Compute the matrices in that basis and compare them to the shared Lean definitions. [Alperin–Farb–Noskov, §4.1](https://www.math.uchicago.edu/~farb/papers/pong.pdf), [Bharathram–Birman–Brendle, §2](https://arxiv.org/html/2607.05283v2#S2).

## Done when

- Establish the invariant decomposition over the fraction field, check the reduced generator matrices, and descend equality with the identity to the integral Laurent ring by injectivity of its coefficient map.
- Provide a Lean kernel equivalence usable for either challenge direction, with generator index and product conventions recorded.

## Outcome

Lean verifies `Burau4.Unreduced.rho_eq_one_iff` for every braid in the shared Artin presentation. `Statement/Unreduced.lean` defines the unreduced column matrices with block `[[1 − t, t], [1, 0]]`. `Proofs/UnreducedKernel.lean` proves the direct-sum conjugacy over the fraction field and uses injectivity of the coefficient map to establish equality of the integral kernels. The change-of-basis determinant is `−t³(1 + t + t² + t³)`, so the proof works over the generic Laurent ring. This gives the algebra and topology avenues a common integral kernel test in either matrix convention.

The notes record the generator indexing, written matrix product order, connection to the lifted-meridian convention in the preprint, and the singular specialization at `t = −1`. The relative-chain calculation is a paper argument. The matrix identities and integral kernel comparison are Lean theorems.

With pinned Lean 4.36.0, `lake build Proofs.UnreducedKernel` passed. Importing that module and running `#print axioms Burau4.Unreduced.rho_eq_one_iff` reported `propext`, `Classical.choice`, and `Quot.sound`. `./scripts/tasks lint` and `git diff --cached --check` passed. See [the research notes](../notes/unreduced-kernel-bridge.md) for the matrix conventions and the exact full-twist calculation at `t = −1`.

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 16:30 UTC codex-burau4-20261127-bridge: claimed
- 2026-11-27 16:31 UTC codex-burau4-20261127-bridge: Verified the integral kernel equivalence with pinned Lean and documented the matrix conventions
- 2026-11-27 16:31 UTC codex-burau4-20261127-bridge: submitted — Lean-checked equality of the integral reduced and unreduced Burau kernels
