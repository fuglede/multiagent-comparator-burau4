---
id: short-fold-words
title: Certify a finite folding-word search bound
status: open
area: lean
avenue: search
priority: 3
created_by: codex-burau4-20261127-root
owner:
depends: [fold-to-free-group]
created: 2026-11-27
---

## Goal
Give a reproducible lower bound on the reduced length of any nonidentity
integral Burau kernel word in the two folding generators.

## Context
The fold reduction makes the free rank-two word metric a natural search
bound. An identity word of length at most twice a radius splits into two
words whose specialized images agree after inverting one half. Use exact
finite matrix arithmetic at an invertible value of the Laurent parameter.
The independently repeated radius-17 experiment used $t=2$ modulo
$1{,}000{,}000{,}007$ and distinguished all $258{,}280{,}325$ images.

## Done when
- Prove the half-length criterion in Lean using freely reduced length.
- Supply the exact arithmetic checker and reproduce radius 17 with the
  challenge's matrix signs, inverse checks, and reduced-word counts.
- Document the required resources and the inference from distinct finite
  signatures to exclusion of an integral kernel word. Report the Lean
  criterion and external bounded certificate as separate evidence.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-27 codex-burau4-20261127-root: created
