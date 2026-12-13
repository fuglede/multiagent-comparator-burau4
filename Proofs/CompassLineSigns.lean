import Proofs.CompassShortSuffix

/-! A four-state scan of the suffix at -1. The derivative of
the returning column counts visits to each transition. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

inductive State where
  | A | B | C | D
  deriving DecidableEq

def State.move : State → Bool → State
  | .A, true => .A
  | .A, false => .B
  | .B, _ => .D
  | .C, true => .B
  | .C, false => .C
  | .D, true => .C
  | .D, false => .A

def State.cost : State → Bool → ℤ
  | .A, true => 0
  | .A, false => 1
  | .B, true => 2
  | .B, false => 1
  | .C, true => 2
  | .C, false => 3
  | .D, true => 4
  | .D, false => -1

def state : List Bool → State
  | [] => .A
  | d :: r => (state r).move d

def toll : List Bool → ℤ
  | [] => 0
  | d :: r => toll r + (state r).cost d

def classify (x y z : ℤ) : State :=
  if x = y then if x = z then .D else .A
  else if x = z then .C else .B

def value (w : List Bool) (i : Fin 3) := eval (-1) (rightSide w i 0)

def charge (w : List Bool) : ℤ :=
  -(value w 0 * slope (rightSide w 0 0) +
    value w 1 * slope (rightSide w 1 0) + value w 2 * slope (rightSide w 2 0))

theorem value_step (d : Bool) (r : List Bool) :
    (value (d::r) 0,value (d::r) 1,value (d::r) 2) =
      let x := value r 0
      let y := value r 1
      let z := value r 2
      if d then (z,-x,y) else (-y,-z,x) := by
  simp only [value,rightSide,pencil_cons,mul_assoc]
  generalize pencil r * vec true = Z
  cases d <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three]

theorem value_sq (w : List Bool) : ∀ i, value w i ^ 2 = 1 := by
  induction w with
  | nil => intro i; fin_cases i <;> simp [value,rightSide,pencil,vec]
  | cons d r ih =>
    have he := value_step d r
    intro i
    cases d <;> simp only [ite_true, Bool.false_eq_true,ite_false,Prod.mk.injEq] at he <;>
      fin_cases i <;> simp [he,ih]

theorem state_spec (w : List Bool) :
    state w = classify (value w 0) (value w 1) (value w 2) := by
  induction w with
  | nil => norm_num [value,rightSide,pencil,vec,classify,state]
  | cons d r ih =>
    rw [state,ih]
    have he := value_step d r
    cases d <;> simp only [ite_true,Bool.false_eq_true,ite_false,Prod.mk.injEq] at he <;>
      rw [he.1,he.2.1,he.2.2] <;>
      rcases sq_eq_one_iff.mp (value_sq r 0) with h|h <;>
      rcases sq_eq_one_iff.mp (value_sq r 1) with k|k <;>
      rcases sq_eq_one_iff.mp (value_sq r 2) with t|t <;>
      rw [h,k,t] <;> decide


theorem charge_step (d : Bool) (r : List Bool) :
    charge (d::r) = charge r +
    (if d then 2 + value r 2 * (value r 0 + value r 1)
      else 1 - value r 1 * (value r 0 + value r 2)) := by
  have hx := value_sq r 0
  have hz := value_sq r 2
  simp only [charge,value,slope,rightSide,pencil_cons,mul_assoc] at *
  generalize pencil r * vec true = Z at *
  cases d <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three,derivative_mul] <;>
    first | linear_combination hx + hz | linear_combination hz

theorem toll_spec (w : List Bool) : charge w = 2 + toll w := by
  induction w with
  | nil => norm_num [charge,slope,value,rightSide,pencil,vec,toll]
  | cons d r ih =>
    rw [charge_step,ih,toll,add_assoc,state_spec]
    congr 1
    congr 1
    cases d <;>
      rcases sq_eq_one_iff.mp (value_sq r 0) with h|h <;>
      rcases sq_eq_one_iff.mp (value_sq r 1) with k|k <;>
      rcases sq_eq_one_iff.mp (value_sq r 2) with t|t <;>
      rw [h,k,t] <;> decide

theorem Carries.signs {w : List Bool} {a : ℕ} (h : Carries w true) (hp : link w = phase w a * disc) :
    state w = .A ∧ toll w = 3*a := by
  have hv : eval (-1 : ℤ) (phase w a) ^ 2 = 1 := by
    simpa [value,h.right hp,vec] using value_sq w 0
  have he : slope (phase w a) = -(a : ℤ)*eval (-1) (phase w a) := by
    have := Ray.slope_power a
    unfold phase slope at *
    rw [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,this,eval_mul]
    ring
  constructor
  · have hn := phase_neg_ne w a
    rw [state_spec]
    simp [value,h.right hp,vec,classify]
    omega
  · have hh := toll_spec w
    unfold slope at he
    simp [charge,value,h.right hp,vec,slope,derivative_mul,he] at hh
    linear_combination -hh + (3*(a : ℤ)+2)*hv

end
end Burau4.Compass.OpenSlot
