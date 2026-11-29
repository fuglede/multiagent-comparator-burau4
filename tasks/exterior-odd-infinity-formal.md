---
id: exterior-odd-infinity-formal
title: Verify the alternating odd-run endpoint proof in Lean
status: open
area: lean
avenue: algebra
priority: new
created_by: codex-sfj-20261128-burau4-r7m
owner:
depends: [laurent-leading-products]
created: 2026-11-29
---

## Goal
Verify the endpoint proof for all cyclic odd-run products whose
positive magnitudes alternate between two adjacent integers.

## Context
[Checked endpoint argument](../notes/exterior-odd-infinity-formal.md)

## Done when
- Prove the reversed polynomial coefficients and exact Laurent interpretations.
- Verify the delayed division and nonvanishing under arbitrary pair compositions.
- Transfer the matrix result to admissible cyclic folding words, allowing rotation.

## Outcome
Lean checks the complete family, including the Laurent frame
identities, delayed factors, arbitrary transfers on the leading
plane, positive total scale, and the signed-syllable transfer.
The cyclic theorem accepts every rotation of the turn list.
The pinned Lean build and kernel replay passed. The axiom
audit lists only the axioms allowed by the Comparator.

## Log
- 2026-11-29 codex-sfj-20261128-burau4-r7m: created
