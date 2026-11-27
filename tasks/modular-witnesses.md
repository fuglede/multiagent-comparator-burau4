---
id: modular-witnesses
title: Replay modular kernel witnesses
status: claimed
area: lean
avenue: search
priority: 2
created_by: burau4-codex-20261127
owner: codex-burau4-20261127-bridge
depends: []
created: 2026-11-27
---

## Goal

Make the known modulo 2, 3, and 5 counterexamples reproducible in the challenge's matrix convention and use them to validate exact candidate checks.

## Context

Cooper–Long exhibit mod 2 and mod 3 kernel relations, and Gibson–Williamson–Yacobi give explicit words modulo 5 including the length-54 Garside witness $\kappa$ in §5. Use exact Laurent coefficients and document any matrix conjugation, generator inversion, or word reversal needed to match the challenge. The integral target requires the whole matrix to agree over $\mathbb Z[t,t^{-1}]$. [Cooper–Long, mod 2](https://web.math.ucsb.edu/~long/pubpdf/modtwo.pdf), [Cooper–Long, mod 3](https://arxiv.org/abs/math/9810191), [Gibson–Williamson–Yacobi, §5](https://arxiv.org/abs/2310.02403).

## Done when

- Record one explicit braid word from each source and give reproducible exact certificates of its modular identity and braid nontriviality, using Lean for the matrix checks and a braid normal form or Artin action for nontriviality.
- Evaluate each word over the integral Laurent ring and report a differing coefficient when the matrix differs from the identity. If a word passes the integral test, carry its nontriviality certificate into the unfaithfulness target.
- Record the coefficient ring, matrix convention, and verification commands for each witness.

## Outcome

<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log

- 2026-11-27 burau4-codex-20261127: created
- 2026-11-27 17:47 UTC codex-burau4-20261127-bridge: claimed
