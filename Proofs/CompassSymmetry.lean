import Proofs.CompassReciprocal

/-! The second entry in the seam identity is the coefficient
reversal of the first, with a known degree bound. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem pairing_pencil (l : List Bool) :
    pairing * reflectM l.length (pencil l) = (pencil (back l)).transpose * pairing := by
  induction l with
  | nil =>
    have he : reflectM 0 1 = 1 := by
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [reflectM,Matrix.one_apply,h,reflect_one]
    rw [show pencil [] = 1 from rfl,show pencil (back []) = 1 from rfl,
      List.length_nil,he,Matrix.transpose_one,one_mul,mul_one]
  | cons d l ih =>
    have hd : ∀ i j, (step (X : ℤ[X]) d i j).natDegree ≤ 1 := by
      simpa [pencil] using pencil_degree [d]
    rw [pencil_cons,List.length_cons,add_comm,reflectM_mul hd (pencil_degree _),
      ← mul_assoc,pairing_step,mul_assoc,ih,show back (d::l) = back l ++ [!d] by simp [back],
      pencil_append,pencil_cons,show pencil [] = 1 from rfl,mul_one,Matrix.transpose_mul,mul_assoc]

theorem opposite_eq (r : List Bool) :
    opposite r = reflect (r.length+2) (bridge false false r) := by
  have hd : ∀ i j, (projector i j).natDegree ≤ 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [projector]
  have he : ((-jump).transpose * (pencil (back r)).transpose) * pairing =
      pairing * reflectM (2+r.length) (projector * pencil r) := by
    rw [reflectM_mul hd (pencil_degree _),← mul_assoc pairing,pairing_proj,mul_assoc,
      ← pairing_pencil,← mul_assoc]
  have ht := trace_move he pairing_det
  rw [← Matrix.transpose_mul,Matrix.trace_transpose,Matrix.trace_mul_comm,
    reflectM_trace,proj_trace,add_comm] at ht
  exact ht

theorem reversed_shift {f : ℤ[X]} {n : ℕ} (h : f.natDegree ≤ n) :
    reflect n f = X^(n-f.natDegree) * f.reverse := by
  have hh := reflect_mul (1 : ℤ[X]) f (F := n-f.natDegree) (G := f.natDegree)
    (by simp) le_rfl
  rw [one_mul,Nat.sub_add_cancel h,reflect_one] at hh
  exact hh

theorem opposite_low (r : List Bool) :
    (opposite r).natTrailingDegree + (bridge false false r).natDegree = r.length + 2 := by
  have hh := bridge_degree false false r
  have hn := bridge_left_ne false r
  rw [opposite_eq,reversed_shift hh,natTrailingDegree_mul (pow_ne_zero _ X_ne_zero)
    (by simpa using hn),natTrailingDegree_X_pow,natTrailingDegree_reverse,add_zero]
  omega

end
end Burau4.Compass
