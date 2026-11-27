import Proofs.PingPongConventions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact Laurent transitions at the gap-one boundary of the cube proof. -/

namespace Burau4.CubePingPong
open scoped Matrix

private noncomputable abbrev u : R := LaurentPolynomial.T (-1)

private theorem t_mul_u : t * u = 1 := by
  change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = (1 : R)
  rw [← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

/-- The unit positive-turn block `HT` in the Laurent basis. -/
noncomputable def positiveTurn : M :=
  !![u - 1, -u, 1; -1, 0, 1; t - 1, 0, 1]

/-- The unit inverse-turn block `HT⁻¹` in the Laurent basis. -/
noncomputable def negativeTurn : M :=
  !![1, 0, u - 1; 1, 0, -1; 1, -t, t - 1]

theorem positiveTurn_eq : positiveTurn = firstMatrix * quarterTurn := by
  simp [positiveTurn, firstMatrix, quarterTurn, sub_eq_add_neg, add_comm]

theorem negativeTurn_eq : negativeTurn = firstMatrix * quarterTurnInv := by
  simp [negativeTurn, firstMatrix, quarterTurnInv, sub_eq_add_neg, add_comm]

/-- Two successive unit inverse-turn blocks preserve first-coordinate dominance. -/
theorem negativeTurn_sq :
    negativeTurn ^ 2 = !![u, t - 1, 1 - t; 0, t, u - t; 0, t - t ^ 2, u + t ^ 2 - t] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, negativeTurn, Matrix.mul_apply, Fin.sum_univ_three, t_mul_u, mul_comm u t,
      sub_mul, mul_sub] <;> ring

/-- Leading terms may move to both lower coordinates after the first two short blocks. -/
theorem negative_positive_vec (x y z : R) :
    negativeTurn *ᵥ (positiveTurn *ᵥ ![x, y, z]) =
      ![(1 - t) * x + u * (z - y), (u - t) * x - u * y, (u - t + t ^ 2) * x - u * y] := by
  funext i
  fin_cases i <;>
    simp [negativeTurn, positiveTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring_nf
  rw [mul_right_comm u x t, mul_comm u t, t_mul_u, one_mul]
  ring

/-- The two-block alternating product fixes a vector of valuation gap one. -/
theorem positive_negative_fixed :
    positiveTurn *ᵥ (negativeTurn *ᵥ ![1 - t + t ^ 2, t ^ 2 - t, t ^ 2]) =
      ![1 - t + t ^ 2, t ^ 2 - t, t ^ 2] := by
  funext i
  fin_cases i <;>
    simp [negativeTurn, positiveTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_mul,
      mul_sub, ← mul_assoc u t, mul_comm u t, t_mul_u, pow_succ] <;> ring_nf


private abbrev Pol := Polynomial ℤ
private abbrev V := Fin 3 → R
private noncomputable abbrev X : Pol := Polynomial.X
private noncomputable abbrev poly : Pol →+* R := Polynomial.toLaurent

/-- The first coordinate leads and determines the next coefficients of the other two. -/
private noncomputable def firstState (a : ℤ) (x y z : Pol) : V :=
  ![poly (Polynomial.C a + X * x),
    poly (X * (Polynomial.C (-a) + X * y)),
    poly (X * (Polynomial.C (-a) + X * z))]

/-- The two lower coordinates have the same nonzero constant term. -/
private noncomputable def lowerState (a : ℤ) (x y z : Pol) : V :=
  ![poly (X * x), poly (Polynomial.C a + X * y), poly (Polynomial.C a + X * z)]

private theorem param_eq : (LaurentPolynomial.T 1 : R) = t := rfl

private theorem step_first_pos (a : ℤ) (x y z : Pol) :
    t • (positiveTurn *ᵥ firstState a x y z) =
      firstState a ((1 - X) * x - X * y + X * (Polynomial.C (-a) + X * z))
        (-x + Polynomial.C (-a) + X * z) ((X - 1) * x + X * z) := by
  funext i
  fin_cases i <;>
    simp [firstState, positiveTurn, param_eq, -Polynomial.toLaurent_X_pow,
      Pi.smul_apply, smul_eq_mul, sub_mul, mul_sub] <;> ring_nf <;> try simp
  linear_combination ((a : R) + t * (a : R) + t * poly x - t ^ 2 * poly y) * t_mul_u

private theorem step_first_neg (a : ℤ) (x y z : Pol) :
    negativeTurn *ᵥ firstState a x y z =
      lowerState a (x + z + Polynomial.C a - X * z)
        (x + Polynomial.C a - X * z)
        (x + Polynomial.C a - X * z - X ^ 2 * (y - z)) := by
  funext i
  fin_cases i <;>
    simp [firstState, lowerState, negativeTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, param_eq, -Polynomial.toLaurent_X_pow, sub_mul, mul_sub] <;> ring_nf
  linear_combination (-(a : R) + t * poly z) * t_mul_u

private theorem step_lower_pos (a : ℤ) (x y z : Pol) :
    t • (positiveTurn *ᵥ lowerState a x y z) =
      firstState (-a) ((1 - X) * x - y + Polynomial.C a + X * z) (z - x) ((X - 1) * x + z) := by
  funext i
  fin_cases i <;>
    simp [firstState, lowerState, positiveTurn, param_eq, -Polynomial.toLaurent_X_pow, Pi.smul_apply, smul_eq_mul, sub_mul, mul_sub, mul_add] <;> ring_nf

  linear_combination (-(a : R) + t * poly x - t * poly y) * t_mul_u

private theorem step_lower_neg (a : ℤ) (x y z : Pol) :
    t • (negativeTurn *ᵥ lowerState a x y z) =
      firstState a (X * x + (1 - X) * z - Polynomial.C a)
        (x - z) (x - X * y + (X - 1) * z) := by
  funext i
  fin_cases i <;>
    simp [firstState, lowerState, negativeTurn, param_eq, -Polynomial.toLaurent_X_pow, Pi.smul_apply, smul_eq_mul, sub_mul, mul_sub, mul_add] <;> ring_nf

  linear_combination ((a : R) + t * poly z) * t_mul_u

/-- A signed unit block in the cyclic form. The inverse turn is indexed by `true`. -/
noncomputable def unitTurn (backward : Bool) : M :=
  if backward then negativeTurn else positiveTurn

/-- Evaluate a list of signed unit blocks in its written matrix order. -/
noncomputable def unitTurnProduct (turns : List Bool) : M :=
  (turns.map unitTurn).prod

private noncomputable def seed : V := firstState 1 0 0 0

private def hasState (lower : Bool) (v : V) : Prop :=
  ∃ (a : ℤ) (x y z : Pol), a ≠ 0 ∧
    v = if lower then lowerState a x y z else firstState a x y z

private theorem hasFirst (a : ℤ) (x y z : Pol) (ha : a ≠ 0) :
    hasState false (firstState a x y z) := ⟨a, x, y, z, ha, rfl⟩

private theorem hasLower (a : ℤ) (x y z : Pol) (ha : a ≠ 0) :
    hasState true (lowerState a x y z) := ⟨a, x, y, z, ha, rfl⟩

private theorem scaled_state (turns : List Bool) :
    ∃ (n : ℕ) (lower : Bool),
      hasState lower (t ^ n • (unitTurnProduct turns *ᵥ seed)) ∧
      turns.length ≤ 2 * n + (if lower then 1 else 0) := by
  induction turns with
  | nil =>
    refine ⟨0, false, ⟨1, 0, 0, 0, one_ne_zero, ?_⟩, by decide⟩
    simp [unitTurnProduct, seed]
  | cons backward turns ih =>
    obtain ⟨n, lower, ⟨a, x, y, z, ha, eq⟩, bound⟩ := ih
    have action :
        t ^ n • (unitTurnProduct (backward :: turns) *ᵥ seed) =
          unitTurn backward *ᵥ (t ^ n • (unitTurnProduct turns *ᵥ seed)) := by
      simp only [unitTurnProduct, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec,
        Matrix.mulVec_smul]
    have action' :
        t ^ (n + 1) • (unitTurnProduct (backward :: turns) *ᵥ seed) =
          t • (unitTurn backward *ᵥ (t ^ n • (unitTurnProduct turns *ᵥ seed))) := by
      rw [pow_succ', ← smul_smul, action]
    cases lower <;> cases backward
    · simp only [Bool.false_eq_true, ite_false] at eq bound
      refine ⟨n + 1, false, ?_, by simp; omega⟩
      rw [action', eq]
      change hasState false (t • (positiveTurn *ᵥ firstState a x y z))
      rw [step_first_pos]
      exact hasFirst _ _ _ _ ha
    · simp only [Bool.false_eq_true, ite_false] at eq bound
      refine ⟨n, true, ?_, by simp; omega⟩
      rw [action, eq]
      change hasState true (negativeTurn *ᵥ firstState a x y z)
      rw [step_first_neg]
      exact hasLower _ _ _ _ ha
    · simp only [ite_true] at eq bound
      refine ⟨n + 1, false, ?_, by simp; omega⟩
      rw [action', eq]
      change hasState false (t • (positiveTurn *ᵥ lowerState a x y z))
      rw [step_lower_pos]
      exact hasFirst _ _ _ _ (neg_ne_zero.mpr ha)
    · simp only [ite_true] at eq bound
      refine ⟨n + 1, false, ?_, by simp; omega⟩
      rw [action', eq]
      change hasState false (t • (negativeTurn *ᵥ lowerState a x y z))
      rw [step_lower_neg]
      exact hasFirst _ _ _ _ ha

private theorem poly_constant (f : Pol) : (poly f).coeff 0 = f.eval 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) (AddMonoidAlgebra.coeff f)
    ((Nat.castEmbedding : ℕ ↪ ℤ) 0) = f.eval 0
  rw [Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding : ℕ ↪ ℤ).injective]
  exact Polynomial.coeff_zero_eq_eval_zero _

private theorem hasState_nonzero_constant {lower : Bool} {v : V} (hv : hasState lower v) :
    ∃ i, (v i).coeff 0 ≠ 0 := by
  obtain ⟨a, x, y, z, ha, rfl⟩ := hv
  cases lower
  · refine ⟨0, ?_⟩
    change (poly (Polynomial.C a + X * x)).coeff 0 ≠ 0
    rw [poly_constant]
    simpa using ha
  · refine ⟨1, ?_⟩
    change (poly (Polynomial.C a + X * y)).coeff 0 ≠ 0
    rw [poly_constant]
    simpa using ha

private theorem scaled_seed_has_zero_constant (n : ℕ) (hn : n ≠ 0) (i : Fin 3) :
    ((t ^ n • seed) i).coeff 0 = 0 := by
  have ht : t = poly X := Polynomial.toLaurent_X.symm
  have hp : ∃ p : Pol, seed i = poly p := by
    fin_cases i <;> exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hp
  rw [Pi.smul_apply, smul_eq_mul, hp, ht, ← map_pow, ← map_mul, poly_constant]
  simp [zero_pow hn]

/-- Every list of at least two signed unit blocks has nonidentity Laurent matrix. -/
theorem unitTurnProduct_ne_one (turns : List Bool) (h : 2 ≤ turns.length) :
    unitTurnProduct turns ≠ 1 := by
  obtain ⟨n, lower, hs, hbound⟩ := scaled_state turns
  have hn : n ≠ 0 := by
    intro hn
    cases lower <;>
      simp only [hn, Nat.mul_zero, Nat.zero_add, Bool.false_eq_true, ite_false, ite_true] at hbound <;> omega
  intro eq
  rw [eq, Matrix.one_mulVec] at hs
  obtain ⟨i, hi⟩ := hasState_nonzero_constant hs
  exact hi (scaled_seed_has_zero_constant n hn i)

end Burau4.CubePingPong
