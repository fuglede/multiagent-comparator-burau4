import Proofs.CompassChunk

/-! The diagonal derivatives at -1 fix the only possible exponent
of a monomial trace. Off the signed permutation, only the value
of an entry is needed. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

def potential (i : Fin 3) : ℤ := ![1,0,2] i

def Jet (n : ℕ) (i j : Fin 3) (f : ℤ[X]) : Prop :=
  if (i.val+n)%3 = j.val then
    3*slope f = (potential i - potential j - n)*eval (-1) f
  else eval (-1) f = 0

variable {n m : ℕ} {i j b : Fin 3} {f g : ℤ[X]}

theorem Jet.add (h : Jet n i j f) (k : Jet n i j g) : Jet n i j (f+g) := by
  unfold Jet slope at *
  split_ifs at * <;> simp only [map_add,eval_add] <;> linear_combination h + k

theorem Jet.mul (h : Jet n i b f) (k : Jet m b j g) : Jet (n+m) i j (f*g) := by
  unfold Jet slope at *
  simp only [derivative_mul,eval_add,eval_mul,Nat.cast_add]
  split_ifs at *
  all_goals try omega
  all_goals try simp only [h,k,mul_zero,zero_mul,add_zero]
  linear_combination eval (-1) g * h + eval (-1) f * k

def JetM (n : ℕ) (A : PM) := ∀ i j, Jet n i j (A i j)

theorem JetM.mul {A B : PM} (h : JetM n A) (k : JetM m B) : JetM (n+m) (A*B) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  exact (((h i 0).mul (k 0 j)).add ((h i 1).mul (k 1 j))).add ((h i 2).mul (k 2 j))

theorem jet_step (d : Bool) : JetM (1+d.toNat) (step X d) := by
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> norm_num [Jet,slope,step,potential]

theorem jet_pencil (w : List Bool) : JetM (w.length+w.count true) (pencil w) := by
  induction w with
  | nil =>
    intro i j
    rw [show pencil [] = 1 from rfl,Matrix.one_apply]
    by_cases h : i = j
    · subst j; simp [Jet,slope]
    · simp [Jet,slope,h]
  | cons d w ih =>
    rw [pencil_cons,show (d::w).length + (d::w).count true =
      1+d.toNat + (w.length+w.count true) by cases d <;> simp <;> omega]
    exact (jet_step d).mul ih


theorem trace_center {w : List Bool} (hc : Closed w) :
    slope (pencil w).trace = -(high w : ℤ) * eval (-1) (pencil w).trace := by
  have he (i : Fin 3) : slope (pencil w i i) = -(high w : ℤ) * eval (-1) (pencil w i i) := by
    have hh := jet_pencil w i i
    unfold Closed at hc
    have ht : w.length + w.count true = 3*high w := by unfold high; omega
    rw [Jet,ite_eq_left (by omega),sub_self,zero_sub,ht] at hh
    push_cast at hh
    linarith
  simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply]
  have ha (p q : ℤ[X]) : slope (p+q) = slope p + slope q := by simp [slope]
  rw [ha,ha,eval_add,eval_add,he,he,he,mul_add,mul_add]

theorem slope_power (n : ℕ) : slope (X^n) = -(n : ℤ) * eval (-1) (X^n) := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    unfold slope at *
    rw [pow_succ,derivative_mul,derivative_X,eval_add,eval_mul,eval_mul,ih,eval_one,eval_mul,eval_X,
      Nat.cast_succ]
    ring

theorem trace_monomial {w : List Bool} (hc : Closed w) {n : ℕ}
    (ht : (pencil w).trace = X^n) : n = high w := by
  have he := trace_center hc
  rw [ht,slope_power] at he
  have hn : eval (-1 : ℤ) (X^n) ≠ 0 := by simp
  have := mul_right_cancel₀ hn he
  omega

end
end Burau4.Compass.Ray
