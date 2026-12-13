import Proofs.CompassNineLattice

/-! On a return, the derivative cost is four times the shift.
A change of potential makes every P away from the origin cost three. -/
namespace Burau4.Compass.Nine
open OpenSlot
noncomputable section

variable {w : List Bool} {a : ℕ}

theorem cost_return (h : Carries w true) (hp : link w = phase w a * disc) :
    total w = 4*(a : ℤ) := by
  obtain ⟨x,y,hx,hb,ht⟩ := orbit w
  rw [at_origin h] at hb ht
  have he : ev (phase w a) = x := by
    have hu := congrArg Prod.fst hb
    simpa [base,col,h.right hp,OpenSlot.vec,rep,scale] using hu
  have hh : inner (row 0) (rep 0) = 2 := by decide
  rw [diff_return h hp,he,inner_scale,← mul_assoc,mul_comm y,hx,one_mul,
    inner_add,inner_scale,hh,tr_add] at ht
  have hv : tr ((a : K)*2) = 4*(a : ℤ) := by
    clear hp ht he
    induction a with
    | zero => simp [tr]
    | succ a ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,tr_add,ih,one_mul,show tr 2 = 4 by decide]
      ring
  omega

def potential : I → ℤ := ![2,0,2,0,1,1,2,2,0]

def qCost : I → ℤ := ![-1,3,2,1,2,0,2,-1,4]

theorem cost_p (i : I) :
    cost true i + potential (move true i) - potential i = if i = 0 then 0 else 3 := by
  fin_cases i <;> decide

theorem cost_q (i : I) :
    cost false i + potential (move false i) - potential i = qCost i := by
  fin_cases i <;> decide

def rest : List Bool → ℕ
  | [] => 0
  | true::r => rest r + if state r = 0 then 1 else 0
  | false::r => rest r

def qSum : List Bool → ℤ
  | [] => 0
  | true::r => qSum r
  | false::r => qSum r + qCost (state r)

theorem accumulated (w : List Bool) :
    total w + potential (state w) - 2 =
      3*((w.count true : ℤ) - rest w) + qSum w := by
  induction w with
  | nil => norm_num [total,potential,state,rest,qSum]
  | cons d w ih =>
    cases d
    · simp [total,state,rest,qSum]
      have := cost_q (state w)
      omega
    · simp [total,state,rest,qSum]
      have := cost_p (state w)
      split_ifs at * <;> omega

theorem cost_formula (h : Carries w true) (hp : link w = phase w a * disc) :
    4*(a : ℤ) = 3*((w.count true : ℤ) - rest w) + qSum w := by
  have he := accumulated w
  rwa [cost_return h hp,at_origin h,show potential 0 = 2 from rfl,add_sub_cancel_right] at he

end
end Burau4.Compass.Nine
