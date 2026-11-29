---
id: laurent-leading-products
title: Verify Laurent leading products and sparse odd-run input matrices
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [signed-syllable-transfer]
created: 2026-11-29
---

## Goal
Connect a cyclic leading-matrix argument to the signed folding
words, and verify the exact input matrices for arbitrary odd
negative runs.

## Context
[Leading-product and odd-run verification](../notes/laurent-leading-products.md)

## Done when
- Prove that the polynomial normalizations compose through changing frames.
- Derive detection at both Laurent endpoints for a closed certificate.
- Verify the sparse odd-run matrix for every positive magnitude and odd run length.

## Outcome
Lean verifies composition of regular polynomial matrices through
integral frames, and detection of signed folding words from a
closed certificate with positive scale and a nonzero constant matrix.
The permitted frames include matrices with nonunit determinant.
A separate verified module gives the eigenframe, the initial
odd-run matrix, and the repeated pair action for arbitrary powers.
It includes the positive unit case. The remaining step in
formalizing the endpoint family is to supply its local polynomial
normalizations and their surviving leading product.

Both modules passed the pinned Lean build and kernel replay.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
