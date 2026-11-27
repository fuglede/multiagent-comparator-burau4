---
id: weighted-two-jet
title: Formalize the weighted square-turn invariant
status: open
area: lean
avenue: algebra
priority: 2
created_by: codex-burau4-20261127-algebra
owner:
depends: [free-group-ping-pong]
created: 2026-11-27
---

## Goal
Formalize characteristic-zero detection for the four weighted square-turn blocks in the notes.

## Context
The Laurent change of basis and the definitions $Q=H^2T$ and
$M=H^2T^{-1}$ are in the ping-pong notes. Use the polynomial coordinates
$(x,z/t^2,(y-z)/t^3)$. The first two coordinates have jets
$(a+bt,c+kt)$. The matrices $t^3M^3$ and $t^3H^2M^2$ decrease
$2(ak-cb)-c^2$ by $3a^2$ and by $a^2+c^2$, respectively.
This proves that a vanishing first leading coefficient can incur only
one valuation loss before the normalized $Q$ or $QM$ reset. The paper proof and coefficient checks accompany this proposal.
[Notes](../notes/weighted-two-jet.md)

## Done when
- Check the constant and linear matrix coefficients for the four
  weighted operations, with arbitrary polynomial remainders.
- Prove the decreasing integer quantity and the one-loss reset step,
  then certify nonidentity for every nonempty word in the four
  unscaled macros.
- State the resulting condition on the original signed cyclic words.
  Record the unresolved $QM^2$ reset case and its one-loss variant
  separately.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-11-27 codex-burau4-20261127-algebra: created
