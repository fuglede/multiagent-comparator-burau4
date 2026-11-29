import Statement.Fold
import Mathlib.Algebra.Polynomial.Div

/-! Compose weighted polynomial steps with a strict first drop. -/

namespace Burau4.WeightedTurn

open scoped Matrix

abbrev Column := Fin 3 → R
abbrev PolynomialColumn := Fin 3 → Polynomial ℤ

/-- The column is polynomial and one of its first two coordinates has a nonzero constant. -/
def Good (v : Column) : Prop :=
  ((v 0).coeff 0 ≠ 0 ∨ (v 1).coeff 0 ≠ 0) ∧
    ∀ i, ∃ p : Polynomial ℤ, p.toLaurent = v i

/-- The initial column for the weighted turning calculation. -/
noncomputable def seed : Column := ![1, 1, 0]

theorem seed_good : Good seed := by
  refine ⟨Or.inl ?_, ?_⟩
  · change (1 : R).coeff 0 ≠ 0
    simp
  · intro i
    fin_cases i
    · exact ⟨1, map_one _⟩
    · exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩

private theorem constant_toLaurent (p : Polynomial ℤ) : p.toLaurent.coeff 0 = p.coeff 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) (AddMonoidAlgebra.coeff p)
    ((Nat.castEmbedding : ℕ ↪ ℤ) 0) = p.coeff 0
  rw [Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding : ℕ ↪ ℤ).injective]

/-- Low coefficients specify an exact common polynomial factor and a surviving leading pair. -/
theorem factor_of_coefficients (v : PolynomialColumn) (k : ℕ)
    (zero : ∀ i d, d < k → (v i).coeff d = 0)
    (pair : (v 0).coeff k ≠ 0 ∨ (v 1).coeff k ≠ 0) :
    ∃ w : PolynomialColumn, Good (fun i => (w i).toLaurent) ∧
      ∀ i, v i = Polynomial.X ^ k * w i := by
  classical
  have hdvd : ∀ i, Polynomial.X ^ k ∣ v i := fun i =>
    Polynomial.X_pow_dvd_iff.mpr (zero i)
  choose w hw using hdvd
  refine ⟨w, ⟨?_, fun i => ⟨w i, rfl⟩⟩, hw⟩
  have coefficient (i : Fin 3) : (v i).coeff k = (w i).coeff 0 := by
    rw [hw i]
    simpa only [Nat.zero_add] using Polynomial.coeff_X_pow_mul (w i) k 0
  simpa only [constant_toLaurent, coefficient] using pair

/-- A factor admits a nonnegative drop at every good column and a positive one at the seed. -/
structure Controlled (A : M) : Prop where
  step (v : Column) (hv : Good v) : ∃ drop : ℕ, Good (t ^ drop • (A *ᵥ v))
  start : ∃ drop : ℕ, 0 < drop ∧ Good (t ^ drop • (A *ᵥ seed))

private theorem scaled_product (matrices : List M)
    (controlled : ∀ A ∈ matrices, Controlled A) (nonempty : matrices ≠ []) :
    ∃ drop : ℕ, 0 < drop ∧ Good (t ^ drop • (matrices.prod *ᵥ seed)) := by
  induction matrices with
  | nil => simp at nonempty
  | cons A matrices ih =>
    have hA := controlled A (List.mem_cons_self ..)
    by_cases empty : matrices = []
    · subst matrices
      simpa only [List.prod_cons, List.prod_nil, mul_one] using hA.start
    have tailControl : ∀ B ∈ matrices, Controlled B := fun B hB =>
      controlled B (List.mem_cons_of_mem A hB)
    obtain ⟨n, hn, goodTail⟩ := ih tailControl empty
    obtain ⟨k, goodProduct⟩ := hA.step _ goodTail
    refine ⟨k + n, by omega, ?_⟩
    simpa only [List.prod_cons, Matrix.mulVec_mulVec, pow_add, mul_smul,
      Matrix.mulVec_smul] using goodProduct

private theorem seed_coeff_zero (n : ℕ) (hn : 0 < n) (i : Fin 3) :
    ((t ^ n • seed) i).coeff 0 = 0 := by
  have ht : t = Polynomial.toLaurent (Polynomial.X : Polynomial ℤ) :=
    Polynomial.toLaurent_X.symm
  have hs : ∃ p : Polynomial ℤ, p.toLaurent = seed i := seed_good.2 i
  obtain ⟨p, hp⟩ := hs
  rw [Pi.smul_apply, smul_eq_mul, ← hp, ht, ← map_pow, ← map_mul,
    constant_toLaurent, Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le_of_lt hn]

/-- A nonempty controlled product cannot have identity Laurent matrix. -/
theorem product_ne_one (matrices : List M) (controlled : ∀ A ∈ matrices, Controlled A)
    (nonempty : matrices ≠ []) : matrices.prod ≠ 1 := by
  obtain ⟨drop, hdrop, good⟩ := scaled_product matrices controlled nonempty
  intro identity
  rw [identity, Matrix.one_mulVec] at good
  rcases good.1 with h | h
  · exact h (seed_coeff_zero drop hdrop 0)
  · exact h (seed_coeff_zero drop hdrop 1)

end Burau4.WeightedTurn
