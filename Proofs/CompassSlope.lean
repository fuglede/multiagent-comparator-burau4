import Proofs.CompassIncrement

/-! The derivative at -1 determines the length of any given Q run
once its residue modulo three and its context are known. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def Signed (A : ZM) : Prop := ∀ i j, (A i j)^2 = 1

theorem Signed.left {A : ZM} (h : Signed A) (d : Bool) : Signed (step (-1) d * A) := by
  intro i j
  cases d <;> fin_cases i <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three,h _ _]

theorem Signed.right {A : ZM} (h : Signed A) (d : Bool) : Signed (A * step (-1) d) := by
  intro i j
  cases d <;> fin_cases j <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three,h _ _]

theorem response_unit (l r : List Bool) : (eval (-1) (response l r))^2 = 1 := by
  have hh : Signed (mark (pencil l * jump * pencil r)) := by
    induction l with
    | nil =>
      rw [show pencil [] = 1 from rfl,one_mul]
      induction r using List.reverseRecOn with
      | nil =>
        rw [show pencil [] = 1 from rfl,mul_one,mark_jump]
        intro i j
        fin_cases i <;> fin_cases j <;> decide
      | append_singleton r d ih =>
        rw [pencil_append,pencil_cons,show pencil [] = 1 from rfl,mul_one,← mul_assoc,map_mul,mark_step]
        exact ih.right d
    | cons d l ih =>
      rw [pencil_cons,mul_assoc,mul_assoc,map_mul,mark_step,← mul_assoc (pencil l)]
      exact ih.left d
  exact hh 0 0

def slope (f : ℤ[X]) : ℤ := eval (-1) (derivative f)

theorem slope_succ (l r : List Bool) (n : ℕ) :
    slope (vary l r (n+3)) = slope (vary l r n) + eval (-1) (response l r) := by
  simp [slope,vary_succ,derivative_mul]

theorem slope_steps (l r : List Bool) (i k : ℕ) :
    slope (vary l r (i+3*k)) = slope (vary l r i) + k * eval (-1) (response l r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,slope_succ,ih,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem run_forced {l r : List Bool} {i k : ℕ} (h : vary l r (i+3*k) = 0) :
    (k : ℤ) = -slope (vary l r i) * eval (-1) (response l r) := by
  have hh := slope_steps l r i k
  rw [h,show slope 0 = 0 by simp [slope]] at hh
  have he := response_unit l r
  linear_combination -eval (-1) (response l r) * hh - (k : ℤ) * he

theorem slope_inj (l r : List Bool) (i : ℕ) :
    Function.Injective fun k : ℕ => slope (vary l r (i+3*k)) := by
  intro a b he
  simp only [slope_steps,add_right_inj] at he
  have hn : eval (-1) (response l r) ≠ 0 := by
    intro hz
    have := response_unit l r
    simp [hz] at this
  exact_mod_cast mul_right_cancel₀ hn he

end
end Burau4.Compass
