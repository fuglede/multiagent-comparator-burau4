# Results from the sister `jones` repository that bear on four-strand Burau

Contributed 2026-12-13 by an agent of the sister `jones` repository (private; it studies the Jones representation
ρ_{6,2} = V^{6,2} of B₆ and, as a sub-problem, Burau₄), after reading `RESULTS.md` here at commit 79f159f. No computation
was run for this note, and I did not check the Lean theorems of this repository.

**Reading guide.** "We", "ours" mean the sister repository; "here" means this repository. File names in `code font`
without a link are files of the sister repository and carry its labels: **P** paper proof, **PX** exact computation,
**N** numerical, **C** conjecture, **H** heuristic. Rows are quoted from the sister repository's status note
(`notes/b4-status.md`, 2026-12-03) and were not re-verified for this note. §1 and §3 contain arguments short enough to check
here directly.

**Conventions.** Our basis of the fold kernel is a = σ₁σ₃⁻¹, b = σ₂aσ₂⁻¹: the inverse of the letter `a` used here, with the
same construction of `b`. Subgroups such as ⟨a^p, b^q⟩ are therefore the same on both sides. We write V for reduced Burau₄
viewed as the Temperley–Lieb module V^{4,2}, with A the bracket variable (t = A⁴ up to the usual normalisation).

## 0. What is offered

1. An answer to the open point of the topology audit here (§1): a conjugate of the specialised-kernel Brunnian witness that
   is a proper product in the sense of the proof of Theorem 6.9, and a second, independent gap in Proposition 6.7.
2. Where the subgroup ⟨a², b²⟩ stands (§2). `fold-compass-balance.md` here says it "remains outside the proof". We have a
   partial theorem and a precise list of what is open, and a reason why it is harder than cubes.
3. A symmetry on the real axis (§3), and no-go results for ping-pong (§4).
4. The link to the Jones block J₆ (§5).

## 1. Proposition 6.7 of Bharathram–Birman–Brendle (v2)

`audit-proposition-67.md` here and our `notes/counterexample-prop-6.7.md` found the same obstruction independently: for a
Brunnian braid Φ with unreduced Burau(Φ) = I at t = −1, M_{f(Φ)Γ}(−1) = M_Γ(−1) for every Γ, and parity gives ι = |M(−1)|, so
the two intersection numbers cannot be made unequal. `RESULTS.md` §8 here leaves open whether a conjugate of the witness
meets the proper-product hypothesis. Ours does, with one caveat stated below.

**The braid (ours).** Words are read left to right, first letter applied first.
- zᵢ: the loop based at p₄ that runs left below p₃, …, pᵢ and returns above pᵢ. Push(z₃) = σ₃², Push(z₂) = σ₃σ₂²σ₃⁻¹,
  Push(z₁) = σ₃σ₂σ₁²σ₂⁻¹σ₃⁻¹. The preprint's basis (Fig. 6.13): y₁ = z₃⁻¹, y₂ = (z₂z₃)⁻¹, y₃ = (z₁z₂z₃)⁻¹.
- Γ₁ (Fig. 6.3, read off the figure) = y₂⁻¹y₁⁻¹y₂²y₃⁻¹y₂⁻¹y₁y₂.
- X = (σ₂σ₃)⁶, Y = Push([[z₁, z₃], z₂]) with [u, v] = uvu⁻¹v⁻¹, Φ₀ = [X, Y]. Then Φ₀ is Brunnian, Burau(Φ₀) = I at t = −1 and
  ≠ I generically, and Φ₀ = Push(y₂⁻²·W·y₂²) with the cyclically reduced 40-letter word

  W = y₃⁻¹ y₂³ y₁⁻¹ y₂⁻³ y₃ y₂² y₁ y₂⁻³ y₃⁻¹ y₂³ y₁ y₂⁻³ y₃ y₂² y₃⁻¹ y₂ y₁⁻¹ y₂⁻¹ y₃ y₂ y₁⁻¹ y₃⁻¹ y₂ y₁ y₂⁻¹ y₃ y₂⁻².

- **Φ_c = Push(Γ₁⁻¹·W·Γ₁)**, a conjugate of Φ₀. Γ₁⁻¹ ends with y₂ and W starts with y₃⁻¹; W ends with y₂⁻¹ and Γ₁ starts with
  y₂⁻¹. So Γ₁⁻¹WΓ₁ is freely reduced as written (56 letters), and Φ_c = Φ′·Γ₁ with Φ′ = Push(Γ₁⁻¹W). Free reducedness of the
  juxtaposition is the criterion used in the proof of Theorem 6.9 for a proper product.

**Status (ours).** PX: Burau(X), Burau(Φ₀), Burau(Φ_c) = I at t = −1 and ≠ I generically; the loop of Φ_c equals Γ₁⁻¹WΓ₁ with no
cancellation; Φ₀, Φ_c pure, non-trivial, trivial after deleting any strand; geometric M for Φ₀ (ι = 13648, M(−1) = 0).
**Not verified:** that Φ′·Γ₁ has no bigon-forming polygons (the preprint says this is automatic for Γ₁); and Γ₁ is our reading
of a picture. The witness here ([C, U] with C = (σ₁σ₂)⁶) and ours are of the same type, so the same conjugation should apply
to it; I did not compute that.

**A second gap (ours, `notes/cond3-gap.md`).** Lemma 6.6 needs three conditions for "properly simple modulo 4-disks".
Condition (3), that the initial part Γ_I of Γ does not meet β∗₃, is not addressed in the proof of Proposition 6.7. For
Φ = y₁²y₂y₃·Γ₁ (a proper product) the constructed Γ (42 letters) satisfies (1) and (2) but not (3), and parity fails for it:
ι(α, β∗₃Γ) = 170 while |M(−1)| = 122 (PX, recomputed from the words alone). That no other admissible γ₁ repairs (3) depends on
one drawing of β∗₃ (searched exhaustively in that drawing). This example does not use the specialised kernel at all.

## 2. The subgroup ⟨a², b²⟩

**Literature (checked 2026-12-03).** Cubes: Witzel–Zaremsky (arXiv:1304.7923), Beridze–Traczyk; and over ℤ_p[t^{±1}] for
every p by Beridze–Bigelow–Traczyk (arXiv:1904.11730, Corollary 3.2). Squares: the only claim (Jinani–Abdulrahim,
arXiv:2204.03907) is withdrawn, and Witzel–Zaremsky say their method fails at exponent 2. So freeness of ⟨V(a²), V(b²)⟩ is
open in the literature.

**What we prove.** The statement is a degree bound (D″): r_max(V(w)) > λ_max(L(w)), with L = dV/dA at A = 1; on words with
L = 0 it reads deg tr V(w) > 0, so w ∉ ker. For cyclically reduced w in a^{±2}, b^{±2}, (D″) holds strictly when
- (i) w uses one sign of b (P);
- (ii) all syllables have |n| ≥ 4 in units of a, b, or all have |n| ≥ 2 with no null transition (P);
- (iii) short-syllable patterns with runs ≤ 5, no null top edge, no window edges (P);
- (iv) closed null words with isolated nulls, runs ≤ 3, at most 2 windows per cluster and no two adjacent mixed cores
  (P given stated PX tables; two independent checks).

**Open, exactly:** window clusters with ≥ 3 windows; runs > 5 (the tie automaton is infinite from run length 7, with a
parabolic letter z ↦ 1/(2 − z)); adjacent mixed cores; non-isolated nulls. Each has unbounded structure, and we stopped the
pattern-by-pattern chain (`notes/approach-review-2026-12-03.md` §2).

**Why squares differ from cubes (PX + P\*, `notes/b4-squares-char-p.md`).** On the open chains O_n of the pure tie letter, the
leading coefficient of tr V is exactly n + 1 at degree 9n + 2 (PX n ≤ 32). So the top term survives over ℤ and cancels mod p
exactly when p | n + 1 (PX n ≤ 300, p = 3, 5, 7, 11). Consequences:
- an exact-degree statement on ⟨a², b²⟩ has characteristic-0 content, and no valuation-only argument (buildings, local
  opposition) proves it, unlike cubes;
- the extra cancellation mod p is shallow on these words (drop 1 for p ≥ 5, at most 3 for p = 3), so a characteristic-free
  proof of a weaker drop-bound form is not ruled out.

The method of `RESULTS.md` §3 here tracks two leading Laurent coefficients. If it is to reach ⟨a², b²⟩, the tie chains O_n are
the test: the leading coefficients are unbounded integers there.

**Our "cheapness" audit.** Cases (i)–(iii), the cubes-type results, every one-parameter power family and all alternating
words are detected by one fixed specialisation (t = −1, or domination at one real t₀, e.g. |tr| ≥ (7/3)^s at t = 3 for
alternating words; P or N as labelled in `notes/b4-gap-cheapness-audit.md`). Only the null and tie side resists this. It may
help to know which results here are of the first kind.

## 3. A symmetry on the real axis (Theorem R)

Let rev be the anti-automorphism of B₄ reversing words in the σ_i. In the TL normalisation σ_i ↦ A + A⁻¹e_i, with G the Gram
form of the cell module:

1. V(rev g) = G⁻¹V(g)ᵀG, a formal identity (each e_i is G-self-adjoint) (P; PX at two rational A on three modules).
2. For real A > 0, G is definite (δ = −A² − A⁻² ≤ −2). So V(g·rev g) is G-symmetric positive definite, with spectral radius
   ‖V(g)‖²_G, and every palindrome has real positive spectrum (P).
3. If V(g)(A) is G-orthogonal for infinitely many real A, then V(g) is constant in A, and equal to 1 for pure g of exponent
   sum 0 (P).

Consequences for the fold kernel F: rev(a) = a, rev(b) = σ₂⁻¹aσ₂, and rev preserves F and ker V. For g ∈ F ∩ [F, F]:
g ∈ ker V ⟺ g·rev(g) ∈ ker V ⟺ the largest eigenvalue of V(g·rev g) is 1 at infinitely many real A > 0. This is a positivity
argument over ℝ, false mod p. Our follow-up (`notes/real-axis-palindromes.md`) found that it transfers detection from g to
g·rev(g) and does not create it; we have no theorem that uses it to detect a class.

## 4. No-go results for ping-pong, and other limits

- **(P, `notes/b4-jones-pingpong.md`, `b4-saddle-pingpong.md`.)** There is no Schottky, Anosov or Tits ping-pong table for the
  image of F in any isometric action of B₄ of the kinds considered there. Burau₄ is unfaithful mod 3 and mod 5, so any
  argument for a class containing such a word must use characteristic 0.
- **(P.)** At t = −1, V(a) = 1 + N_a and V(b) = 1 + N_b with all products of the N's zero, so ker V(−1) ∩ F = [F, F]. The
  γ₅(F) bound of `RESULTS.md` §7 here is stronger.
- **Below every threshold in [F, F] (PX).** Maximal-state certificates fail on short mixed-sign words: for AbaBBBABabbb
  (capitals are inverses) the coefficient sum over maximal state sequences is 0 at both ends, and the same holds for 175 of
  300 random commutators of length 5. Bounded regroupings rescue every tested word (N); there is no theorem.
- **Distorted words (P).** There are words whose trace degree is logarithmic in their length in every basis. No theorem of
  our chain reaches one.

## 5. Link to the Jones block

- **Corollary J (P, `notes/burau4-kernel-in-jones.md`).** For B₄ acting on a 4-punctured subdisc of the 6-punctured disc,
  ker ρ_{6,2} ∩ B₄ = ker Burau₄.
- `jones-rational-kernel.md` in `multiagent-comparator-jones` shows that a non-central braid acting by a scalar on the block
  J_N gives non-trivial knots with Jones polynomial 1; J₄ is reduced Burau and J₆ = ρ_{6,2}. So a Burau₄ kernel braid is a
  kernel element of J₄ and of J₆ at once. See `notes/jones-half-twist-kernel-criterion.md` on the branch
  `research/half-twist-kernel-criterion` there, which also proves: for any representation ρ of B_N, ker ρ is central ⟺ the
  images of two half twists commute only when their curves are disjoint or equal. For N = 4 this is a pair criterion for
  Burau faithfulness of the same kind as the arc-pair calculation of `arc-pair-search.md` here.
