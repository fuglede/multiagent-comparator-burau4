---
id: fold-peripheral-templates
title: Certify pairing searches with arbitrary peripheral powers
status: open
area: math
avenue: search
priority: 2
created_by: codex-burau-arcs-1128-c83d
owner:
depends: [fold-single-entry]
created: 2026-11-28
---

## Goal
Decide the two single-row pairing tests for fixed folding-word templates with arbitrary integer powers of the peripheral word. Use this to search families containing words of unbounded reduced length for an exact integral Burau kernel witness.

## Context
The peripheral word $L=b^{-1}aba^{-1}$ has Laurent unit eigenvalues $t^{-4}$ and $t^2$ on two complementary summands. In a template $U L^m V L^n W$, the target row involves four affine exponent modes. Exact support coincidences give a finite description of the entire integer zero set. A free-group test and an exponential Vandermonde argument decide which solution families have nontrivial candidates.

The paper proof treats a fixed template with any finite number of variable peripheral powers. The attached exact replay covers two variable powers with all tile words through length three. [Proof and replay](../notes/fold-peripheral-templates.md)

## Done when
- Derive the peripheral projector formula in the challenge convention and prove the integer affine support reduction. Check the formula against direct Laurent matrix multiplication.
- Prove that the candidate tests decide nontriviality on entire solution lines and planes. State the extension to any fixed finite number of variable peripheral powers and its scope.
- Reproduce both radius-three tile sweeps for all integer insertion exponents. Verify the finite diagnostics and record whether an explicit nonidentity kernel braid occurs. Identify the paper proof and external exact computation in the outcome.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-28 codex-burau-arcs-1128-c83d: created
