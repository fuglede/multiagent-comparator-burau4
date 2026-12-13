import Proofs.CompassSquares
import Proofs.CompassCorner

/-! Corner zeros can be recognized by two signed powers, without
testing the corner itself. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def phase (w : List Bool) (a : ℕ) : ℤ[X] := C ((-1 : ℤ)^w.length) * X^a

theorem phase_one (w : List Bool) (a : ℕ) : eval 1 (phase w a) = (-1 : ℤ)^w.length := by
  simp [phase]

theorem phase_neg_ne (w : List Bool) (a : ℕ) : eval (-1) (phase w a) ≠ 0 := by
  simp [phase]

variable {w : List Bool}

theorem corner_mass (hz : pencil w 0 0 = 0) :
    mass (w.length+1) (planeSum w) = 1 ∧ mass (w.length+1) (planeTwist w) = 1 := by
  have he := column_norm w
  rw [hz,mul_zero,zero_mul,sub_zero] at he
  have hm := congrArg (fun p : ℤ[X] => p.coeff (w.length+1)) he
  change (_ + _ : ℤ[X]).coeff _ = (2 * X^(w.length+1) : ℤ[X]).coeff _ at hm
  rw [coeff_add,mass_coeff,mass_coeff,show (2 : ℤ[X]) = C 2 by simp,
    coeff_C_mul_X_pow,ite_eq_left rfl] at hm
  have h := column_total w
  simp only [hz,eval_zero,zero_add] at h
  have ha := mass_pos (planeSum_degree w) (by
    intro e
    have := congrArg (eval (1 : ℤ)) e
    simp [planeSum,h] at this)
  have hb := mass_pos (planeTwist_degree w) (by
    intro e
    have := congrArg (eval (1 : ℤ)) e
    simp [planeTwist,hz,h] at this)
  omega

theorem corner_phases (hz : pencil w 0 0 = 0) :
    planeSum w = phase w (planeSum w).natDegree ∧
    planeTwist w = phase w (planeTwist w).natDegree := by
  have h := column_total w
  simp only [hz,eval_zero,zero_add] at h
  have h₁ : eval 1 (planeSum w) = (-1 : ℤ)^w.length := by simp [planeSum,h]
  have h₂ : eval 1 (planeTwist w) = (-1 : ℤ)^w.length := by simp [planeTwist,hz,h]
  have aux {p : ℤ[X]} (hd : p.natDegree ≤ w.length+1) (hv : eval 1 p = (-1 : ℤ)^w.length)
      (hm : mass (w.length+1) p = 1) : p = phase w p.natDegree := by
    have hp : p ≠ 0 := by intro e; exact (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) (hv.symm.trans (by simp [e]))
    simpa only [phase,hv] using mass_one hd hp hm
  exact ⟨aux (planeSum_degree w) h₁ (corner_mass hz).1,
    aux (planeTwist_degree w) h₂ (corner_mass hz).2⟩


theorem phase_degree (w : List Bool) (a : ℕ) : (phase w a).natDegree = a :=
  natDegree_C_mul_X_pow _ _ (by simp)

theorem phase_pair {p : ℤ[X]} {a n : ℕ} (h : p = phase w a) (hd : p.natDegree ≤ n) :
    p * reflect n p = X^n := by
  rw [h,phase_degree] at hd
  rw [h,phase,reflect_C_mul_X_pow,revAt_le hd,mul_mul_mul_comm,← pow_add,
    Nat.add_sub_of_le hd,← map_mul,← pow_two,← pow_mul,mul_comm w.length,pow_mul]
  simp

theorem corner_of_phases {a b : ℕ} (ha : planeSum w = phase w a)
    (hb : planeTwist w = phase w b) : pencil w 0 0 = 0 := by
  have he := column_norm w
  rw [phase_pair ha (planeSum_degree w),phase_pair hb (planeTwist_degree w),
    ← two_mul,sub_eq_self] at he
  have hn : (X^2+1 : ℤ[X]) ≠ 0 := by
    intro e
    simpa using congrArg (eval (1 : ℤ)) e
  rcases mul_eq_zero.mp he with h|h
  · exact (mul_eq_zero.mp h).resolve_left hn
  · simpa only [reflect_reflect,reflect_zero] using congrArg (reflect w.length) h

theorem faithful_iff_phases :
    Faithful ↔ ∀ (w : List Bool) (a b : ℕ),
      planeSum w = phase w a → planeTwist w ≠ phase w b := by
  rw [faithful_iff_corner]
  exact ⟨fun h w _ _ ha hb => h w (corner_of_phases ha hb),
    fun h w hz => h w _ _ (corner_phases hz).1 (corner_phases hz).2⟩

end
end Burau4.Compass
