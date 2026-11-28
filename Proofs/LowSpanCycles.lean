import Proofs.NormalizedReflectionFrame
import Mathlib.Algebra.BigOperators.Fin

/-! The integral turn calculation and cyclic count for a six-edge orbit cycle. -/

namespace Burau4.LowSpanCycles

open LaurentPolynomial Matrix
open NormalizedReflectionFrame (form)

noncomputable section

local notation "s" => LaurentNorm.s
local notation "adj" => MatrixAnisotropyBridge.adj LaurentPolynomial.invert.toRingEquiv

/-- From the frame `(vᵢ₋₁, vᵢ, nᵢ)`, take the new first vector to be
`vᵢ` and the new second vector to be `d vᵢ₋₁ + q nᵢ`. -/
def turn (d q : R) : M := !![0, d, -s * invert q; 1, 0, 0; 0, q, invert d]

/-- A norm-one turn is invertible over the Laurent ring. -/
theorem turn_det (d q : R) (hn : LaurentNorm.scalar d + s * LaurentNorm.scalar q = 1) :
    (turn d q).det = -1 := by
  simp only [LaurentNorm.scalar] at hn
  simp [turn, Matrix.det_fin_three]
  linear_combination -hn

/-- The transported frame has the same diagonal Hermitian form. -/
theorem turn_isometry (d q : R) (hn : LaurentNorm.scalar d + s * LaurentNorm.scalar q = 1) :
    adj (turn d q) * form * turn d q = form := by
  have hs : invert s = s := by simp [LaurentNorm.s, add_comm]
  have hbar (x : R) : invert (invert x) = x := involutive_invert x
  simp only [LaurentNorm.scalar] at hn
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, form, MatrixAnisotropyBridge.adj, Matrix.mul_apply, Fin.sum_univ_three,
      hs, hbar] <;>
    first | (solve | ring) | linear_combination hn | linear_combination s * hn

/-- Transport the initial edge frame through the four internal path vertices. -/
def fourTurns (d q : Fin 4 → R) : M :=
  turn (d 0) (q 0) * turn (d 1) (q 1) * turn (d 2) (q 2) * turn (d 3) (q 3)

private theorem four_turn_entry (d q : Fin 4 → R) :
    fourTurns d q 0 1 = -s *
      (d 3 * q 1 * invert (q 0) + q 3 * invert (q 2) * d 0 +
        q 3 * invert (d 2) * invert (d 1) * invert (q 0)) := by
  simp [fourTurns, turn, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Orthogonality between the first and last axes of a five-edge path
gives the three-term closure equation in the four turns. -/
theorem closing_equation (frame : M) (d q : Fin 4 → R)
    (hframe : adj frame * form * frame = form)
    (closed : (adj frame * form * (frame * fourTurns d q)) 0 1 = 0) :
    d 3 * q 1 * invert (q 0) + q 3 * invert (q 2) * d 0 +
      q 3 * invert (d 2) * invert (d 1) * invert (q 0) = 0 := by
  rw [← Matrix.mul_assoc, hframe] at closed
  have hentry : fourTurns d q 0 1 = 0 := by
    simpa [form, Matrix.diagonal_mul] using closed
  have hs : s ≠ 0 := by
    intro hz
    have he := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hz
    norm_num [LaurentNorm.s, eval₂_T] at he
  rw [four_turn_entry] at hentry
  exact (mul_eq_zero.mp hentry).resolve_left (neg_ne_zero.mpr hs)

/-- The middle-turn equation becomes a unit norm by completing the norm
with the reciprocal coefficient `D`. -/
theorem complete_norm (D d r : R) (hD : invert D = D) (hr : LaurentNorm.scalar r = 1)
    (hn : LaurentNorm.scalar d + D * LaurentNorm.scalar (d + r) = 1) :
    LaurentNorm.scalar ((1 + D) * d + D * r) = 1 := by
  calc
    _ = (1 + D) * (LaurentNorm.scalar d + D * LaurentNorm.scalar (d + r)) -
        D * LaurentNorm.scalar r := by
      simp only [LaurentNorm.scalar, map_add, map_mul, map_one, hD]
      ring
    _ = 1 := by rw [hn, hr]; ring

private theorem sum_six (f : Fin 6 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- If each four consecutive positions in a six-cycle have weight at least
`k`, the total weight is at least half of `3 * k`. -/
theorem cycle_count (f : Fin 6 → ℕ) (k : ℕ)
    (window : ∀ i, k ≤ f i + f (i + 1) + f (i + 2) + f (i + 3)) :
    3 * k ≤ 2 * (∑ i, f i) := by
  have h₀ := window 0
  have h₂ := window 2
  have h₄ := window 4
  simp only [Fin.reduceAdd] at h₀ h₂ h₄
  rw [sum_six]
  omega

/-- An adjacent pair can use only the weight above the four-position lower
bound, since the other four positions form one of the windows. -/
theorem adjacent_count (f : Fin 6 → ℕ) (k : ℕ)
    (window : ∀ i, k ≤ f i + f (i + 1) + f (i + 2) + f (i + 3)) (i : Fin 6) :
    f i + f (i + 1) + k ≤ ∑ j, f j := by
  have h := window (i + 2)
  fin_cases i <;> simp [sum_six] at h ⊢ <;> omega

end


/-- The column permutation of a turn at a primitive sixth root. The Boolean
indicates that the off-axis coefficient vanishes at this specialization. -/
def specializedPermutation (offAxisZero : Bool) : Equiv.Perm (Fin 3) :=
  if offAxisZero then Equiv.swap 0 1 else Equiv.swap 0 1 * Equiv.swap 1 2

/-- If the off-axis coefficient is nonzero at alternating positions,
a closed cycle has nonzero off-axis coefficients at all six positions. -/
theorem alternating_specialization (a b c : Bool) :
    specializedPermutation a * specializedPermutation false *
      specializedPermutation b * specializedPermutation false *
      specializedPermutation c * specializedPermutation false = 1 →
    a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> decide

end Burau4.LowSpanCycles
