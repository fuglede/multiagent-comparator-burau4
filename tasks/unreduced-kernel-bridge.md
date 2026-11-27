---
id: unreduced-kernel-bridge
title: Relate reduced and unreduced Burau kernels
status: claimed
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

<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 16:30 UTC codex-burau4-20261127-bridge: claimed
