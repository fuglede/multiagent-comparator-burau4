import Proofs.CompassGateEdge

/-! Track the last column to measure a path independently of both end powers. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col Crest

def tailCol (x : F2) : Col := ⟨X x 0 2,X x 1 2,X x 2 2⟩
def look (j : ℤ) (x : F2) := if j<0 then (tailCol x).swap else tailCol x
def origin : Col := ⟨0,0,1⟩

theorem last_pos (x : F2) : tailCol (crossGen*x) = Col.step (tailCol x) := by
  simp [tailCol,X_mul,cross_X.1,Col.step,Col.pair,mirror,Matrix.mul_apply,Fin.sum_univ_three,exch,refl]

theorem last_neg (x : F2) :
    (tailCol (crossGen⁻¹*x)).swap = Col.step (tailCol x).swap := by
  simp [tailCol,X_mul,cross_X.2,Col.step,Col.pair,swap,mirror,Matrix.mul_apply,Fin.sum_univ_three,exch,refl]

theorem last_forward (n : ℕ) (x : F2) :
    tailCol (crossGen^(n:ℤ)*x) = Col.run n (tailCol x) := by
  induction n with
  | zero => simp [run_zero]
  | succ n ih => rw [Nat.cast_succ,add_comm,zpow_add,zpow_one,mul_assoc,last_pos,ih,run_succ]

theorem last_backward (n : ℕ) (x : F2) :
    (tailCol (crossGen^(-(n:ℤ))*x)).swap = Col.run n (tailCol x).swap := by
  induction n with
  | zero => simp [run_zero]
  | succ n ih =>
    rw [Nat.cast_succ,neg_add_rev,zpow_add,zpow_neg_one,mul_assoc,last_neg,ih,run_succ]

theorem last_axis (k : ℤ) (x : F2) :
    tailCol (axisGen^k*x) = change k (tailCol x).swap := by
  simp [tailCol,X_mul,axis_matrix,diagonalStep,change,swap]

theorem last_read (j : ℤ) (x : F2) :
    look j (crossGen^j*x) = Col.run j.natAbs (look j x) := by
  unfold look
  split
  next h =>
    conv_lhs => rw [show j= -(j.natAbs:ℤ) by omega]
    exact last_backward _ _
  next h =>
    conv_lhs => rw [show j= (j.natAbs:ℤ) by omega]
    exact last_forward _ _

theorem last_start (j : ℤ) : look j (crossGen^j) = Col.run j.natAbs origin := by
  rw [← mul_one (crossGen^j),last_read]
  have e : tailCol 1 = origin := by simp [tailCol,origin,X_one]
  rw [look,e]
  split <;> rfl

theorem last_pivot (i j k : ℤ) (x : F2) (e : Crest.flip i j=true) :
    look j (crossGen^j*(axisGen^k*x)) =
      Col.run j.natAbs (change (Crest.power j k) (look i x)) := by
  rw [last_read]
  by_cases a : i<0 <;> by_cases b : j<0 <;>
    simp [Crest.flip,a,b] at e <;> simp [look,a,b,last_axis,Crest.power,change,swap]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
