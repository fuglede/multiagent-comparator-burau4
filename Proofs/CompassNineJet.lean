import Proofs.CompassNineData

/-! The value and logarithmic derivative of the returning column
at the cube root. No choice of complex embedding is needed. -/
namespace Burau4.Compass.Nine
open Polynomial OpenSlot
noncomputable section

def ev : ℤ[X] →+* K := eval₂RingHom (Int.castRingHom _) z
def jet (p : ℤ[X]) : K := z * ev (derivative p)

theorem ev_X : ev X = z := eval₂_X _ _

theorem jet_mul (f g : ℤ[X]) : jet (f*g) = jet f * ev g + ev f * jet g := by
  simp [jet,derivative_mul]
  ring

theorem jet_phase (w : List Bool) (a : ℕ) :
    jet (phase w a) = (a : K) * ev (phase w a) := by
  have he (n : ℕ) : jet (X^n) = (n : K) * ev (X^n) := by
    induction n with
    | zero => simp [jet]
    | succ n ih =>
      rw [pow_succ,jet_mul,ih,map_mul,Nat.cast_succ,show jet X = z by simp [jet],ev_X]
      ring
  rw [phase,jet_mul,he,map_mul,show jet (C ((-1 : ℤ)^w.length)) = 0 by simp only [jet,derivative_C,map_zero,mul_zero]]
  ring

def col (F : ℤ[X] → K) (A : PM) : V := (F (A 0 0),F (A 1 0),F (A 2 0))
def base (w : List Bool) := col ev (rightSide w)
def diff (w : List Bool) := col jet (rightSide w)

theorem base_cons (d : Bool) (w : List Bool) :
    base (d::w) = act d (base w) := by
  simp only [base,rightSide,pencil_cons,mul_assoc]
  generalize pencil w * OpenSlot.vec true = A
  cases d <;> simp [col,act,step,Matrix.mul_apply,Fin.sum_univ_three,ev_X] <;> ring

theorem diff_cons (d : Bool) (w : List Bool) :
    diff (d::w) = act d (diff w) + changeCol d (base w) := by
  simp only [base,diff,rightSide,pencil_cons,mul_assoc]
  generalize pencil w * OpenSlot.vec true = A
  cases d <;> simp [col,act,step,changeCol,Matrix.mul_apply,Fin.sum_univ_three,
    jet,derivative_mul,ev_X] <;> constructor <;> ring

theorem base_nil : base [] = rep 0 := by
  simp [base,col,rightSide,pencil,OpenSlot.vec,rep,ev_X]

theorem diff_nil : diff [] = (0,-z,z) := by
  simp [diff,col,rightSide,pencil,OpenSlot.vec,jet]

theorem diff_return {w : List Bool} {a : ℕ}
    (h : Carries w true) (hp : link w = phase w a * disc) :
    diff w = scale (ev (phase w a)) (scale (a : K) (rep 0) + diff []) := by
  rw [diff,diff_nil,h.right hp]
  simp only [col,Matrix.smul_apply,smul_eq_mul,OpenSlot.vec]
  change (jet (phase w a * 1), jet (phase w a * -X), jet (phase w a * X)) = _
  rw [mul_one,mul_neg,show ∀ p : ℤ[X], jet (-p) = -jet p by intro; simp [jet],jet_mul,jet_phase,ev_X]
  simp [scale,rep,show jet X = z by simp [jet]]
  (repeat' apply And.intro) <;> ring

end
end Burau4.Compass.Nine
