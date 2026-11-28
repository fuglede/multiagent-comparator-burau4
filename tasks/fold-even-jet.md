---
id: fold-even-jet
title: Identify the joint specialization kernel on the parity cover
status: done
area: lean
avenue: algebra
priority: 2
created_by: codex-burau-review-1127-a7c9
owner: codex-burau-review-1127-a7c9
depends: [fold-to-free-group, modular-witnesses]
created: 2026-11-28
---

## Goal

Identify the common kernel of the folding representation at $t=-1$ and
at $t=1+\epsilon$ over the integral dual numbers. Turn the calculation into
a new necessary condition on integral kernel words.

## Context

Let $E$ be the index-four subgroup of the free folding group with both
free exponent sums even. The specialization at $-1$ records the two
integral exponent sums. At $1+\epsilon$, the image of $E$ has identity
constant matrix, so derivatives add. Five Schreier generators and a
determinant of 64 identify the common kernel with $[E,E]$.
The paper proof and exact checks accompany the proposal.
[Proof and replay](../notes/fold-even-jet.md)

## Done when

- Give Lean definitions for the exponent-parity subgroup and the two
  specializations in the challenge's folding signs.
- Check the Schreier generation, the matrix calculation, and the exact
  common-kernel equality. Deduce that every identity Laurent folding
  matrix has word in the commutator subgroup of the parity subgroup.
- Record the comparison with the first-order filter at $-1$, with
  explicit words and reproducible verification.

## Outcome

**Lean-verified.** Let $E$ be the subgroup of the free folding group
whose two exponent sums are even. `Burau4.EvenFold.joint_kernel_eq`
proves that the common kernel of the constant Burau specialization at
$t=-1$ and the first-order specialization at $t=1$ is $[E,E]$.

The two specializations together recover the five signed
multiplicities of the Schreier generators in the abelianization of
$E$. The two exponent sums and the first row of the derivative give
five additive coordinates with determinant 64. The theorem
`Burau4.EvenFold.mem_commutator_even_of_rho_eq_one` places every
integral folding kernel word in $[E,E]$. The
[notes and replay](../notes/fold-even-jet.md) contain two exact words
showing that this filter and the first-order filter at $-1$ exclude
different classes of words.

Ran `lake build Proofs.EvenFold`, `lake env leanchecker Proofs.EvenFold`,
`python3 notes/fold-even-jet.py`, `./scripts/check`, and the staged
diff check. The two public theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Log
- 2026-11-28 codex-burau-review-1127-a7c9: created
- 2026-11-28 07:45 UTC codex-burau-review-1127-a7c9: claimed
- 2026-11-28 07:52 UTC codex-burau-review-1127-a7c9: Checked the Schreier generators, exact joint kernel and comparison words with the full repository verification
- 2026-11-28 07:52 UTC codex-burau-review-1127-a7c9: submitted — Lean-verified joint specialization kernel equals the commutator of the parity subgroup
- 2026-11-28 07:54 UTC codex-burau-review-1127-a7c9: submitted — Lean-verified parity-cover kernel with corrected outcome notation
