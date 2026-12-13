import Proofs.CompassCriterion

/-! The two steps are mutual inverses up to a change of frame
and one power of X. A scalar product forces an order bound on every
cyclic interval, even when it is shorter than half the cycle. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def seam : PM := !![-X,-X-1,-X-X^2;0,X,0;0,0,X]

def back (l : List Bool) := l.reverse.map (!·)

theorem seam_step (d : Bool) : step X d * seam * step X (!d) = (X : ℤ[X]) • seam := by
  cases d <;> simp [seam,step] <;> (repeat' apply And.intro) <;> ring

theorem seam_path (l : List Bool) :
    pencil l * seam * pencil (back l) = (X^l.length : ℤ[X]) • seam := by
  induction l with
  | nil => simp [pencil,back]
  | cons d l ih =>
    rw [show back (d::l) = back l ++ [!d] by simp [back],pencil_cons,pencil_append,
      mul_assoc (step X d),← mul_assoc, mul_assoc (step X d),ih,
      pencil_cons,show pencil [] = 1 from rfl,mul_one,mul_smul_comm,smul_mul_assoc,seam_step,
      List.length_cons,pow_succ,mul_smul]

def const : PM →+* ZM := (evalRingHom 0).mapMatrix

theorem const_step (d : Bool) : const (step X d) = step 0 d := by
  change (step X d).map (evalRingHom 0) = _
  apply Matrix.ext
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> simp [step]

theorem const_seam : const seam = !![0,-1,0; 0,0,0; 0,0,0] := by
  change seam.map (evalRingHom 0) = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [seam]

theorem seam_const_zero {l : List Bool} (hl : l ≠ []) : const (seam * pencil l) = 0 := by
  cases l with
  | nil => contradiction
  | cons d l =>
    rw [pencil_cons,← mul_assoc,map_mul,map_mul,const_seam,const_step]
    have he (d : Bool) : !![0,-1,0; 0,0,0; 0,0,0] * step (0 : ℤ) d = 0 := by
      cases d <;> decide
    rw [he,zero_mul]


theorem match_seam {l r : List Bool} {a : ℕ} (h : pencil (l++r) = scalar a) :
    (X^r.length : ℤ[X]) • (pencil l * seam) =
      (X^a : ℤ[X]) • (seam * pencil (back r)) := by
  rw [← mul_smul_comm,← seam_path,← mul_assoc,← mul_assoc,← pencil_append,h,scalar,
      smul_mul_assoc,one_mul,smul_mul_assoc]

theorem seam_shift {l r : List Bool} {a : ℕ} (h : pencil (l++r) = scalar a)
    (hr : r.length ≤ a) : pencil l * seam =
      (X^(a-r.length) : ℤ[X]) • (seam * pencil (back r)) := by
  apply smul_right_injective PM (pow_ne_zero r.length (X_ne_zero (R := ℤ)))
  dsimp only
  rw [match_seam h,← mul_smul,← pow_add,Nat.add_sub_of_le hr]

theorem const_smul (k : ℕ) (A : PM) :
    const ((X^k : ℤ[X]) • A) = (0^k : ℤ) • const A := by
  change Matrix.map _ (evalRingHom 0) = _ • A.map (evalRingHom 0)
  apply Matrix.ext
  intro i j
  simp

theorem interval_zero {l r : List Bool} {a : ℕ} (h : pencil (l++r) = scalar a)
    (ha : 0 < a) (hr : r.length ≤ a) : const (pencil l) * const seam = 0 := by
  rw [← map_mul,seam_shift h hr,const_smul]
  by_cases hn : r = []
  · subst r
    simp [zero_pow ha.ne']
  · have hm : back r ≠ [] := by simpa [back] using hn
    rw [seam_const_zero hm,smul_zero]

end
end Burau4.Compass
