import Proofs.CompassNineMatrix

/-! The finite phase and a single integer per start specify the
normalized derivative pairing. Its other coordinate telescopes. -/
namespace Burau4.Compass.Nine
noncomputable section

def mulPhase (i : I) : List Bool → K
  | [] => 1
  | d :: r => mulPhase i r * factor d (finish i r)

def inverse (i : I) : List Bool → K
  | [] => 1
  | d :: r => inverse i r * invFactor d (finish i r)

def fee (i : I) : List Bool → ℤ
  | [] => 0
  | d :: r => fee i r + cost d (finish i r)

def height : I → ℤ := ![0,-1,-2,-2,-2,-1,-1,-1,0]

def localChange (i : I) (d : Bool) :=
  invFactor d i * inner (row (move d i)) (changeCol d (rep i))

def observed (i : I) (w : List Bool) :=
  inverse i w * inner (row (finish i w)) (mult (derivM w) (rep i))

theorem local_im (i : I) (d : Bool) :
    (localChange i d).im = height (move d i) - height i := by
  cases d <;> fin_cases i <;> decide

theorem phase_unit (i : I) (w : List Bool) : mulPhase i w * inverse i w = 1 := by
  induction w with
  | nil => simp [mulPhase,inverse]
  | cons d w ih =>
    rw [mulPhase,inverse,mul_mul_mul_comm,ih,(table _ _).1,one_mul]

theorem value_rep (i : I) (w : List Bool) :
    mult (valueM w) (rep i) = scale (mulPhase i w) (rep (finish i w)) := by
  induction w with
  | nil => simp [value_nil,mult_one,finish,mulPhase,scale]
  | cons d w ih =>
    rw [value_cons,ih,act_scale,(table _ _).2.1,scale_scale,mulPhase,finish]

theorem observed_step (i : I) (d : Bool) (w : List Bool) :
    observed i (d::w) = observed i w + localChange (finish i w) d := by
  obtain ⟨hf,_,hr,_⟩ := table d (finish i w)
  rw [observed,observed,inverse,finish,deriv_cons,value_rep,inner_add,inner_act,hr,scale_inner,
    change_scale,inner_scale,mul_add,localChange]
  congr 1
  · rw [← mul_assoc, mul_assoc (inverse _ _),mul_comm (invFactor _ _),hf,mul_one]
  · rw [← mul_assoc,mul_right_comm (inverse _ _),mul_comm (inverse _ _),phase_unit,one_mul]

theorem observed_spec (i : I) (w : List Bool) :
    tr (observed i w) = fee i w ∧
    (observed i w).im = height (finish i w) - height i := by
  induction w with
  | nil => simp [observed,deriv_nil,inverse,finish,mult,inner,fee,tr]
  | cons d w ih =>
    rw [observed_step,tr_add,QuadraticAlgebra.im_add,ih.1,ih.2,fee,finish,local_im]
    exact ⟨congrArg (fee i w + ·) (table _ _).2.2.2,by omega⟩

theorem fee_weight (i : I) (w : List Bool) :
    fee i w + potential (finish i w) - potential i =
      3*(w.count true : ℤ) + w.count false + weight i w := by
  unfold weight
  induction w with
  | nil => simp [fee,fees,hits,finish]
  | cons d w ih =>
    cases d
    · simp [fee,fees,hits,finish]
      have := cost_q (finish i w)
      omega
    · simp [fee,fees,hits,finish]
      have := cost_p (finish i w)
      split_ifs at * <;> omega

end
end Burau4.Compass.Nine
