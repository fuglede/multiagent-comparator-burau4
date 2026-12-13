import Proofs.CompassPolePhase

/-! Normalize the top-left entry by the signed exponent computed at minus one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem parity_add (i j : ℤ) : parity (i+j) = parity i * parity j := by
  unfold parity
  split_ifs <;> omega

theorem parity_rate (i k : ℤ) : parity (rate i k) = parity k := by
  rcases (crossing i).tag with e|e <;> simp [rate,e,parity_neg]

structure Tag (x : F2) (n : ℤ) : Prop where
  base : valueN x = axis0 (parity n)
  slope : linear x 0 0 = -n*parity n

theorem Tag.mul {x y : F2} {m n : ℤ} (a : Tag x m) (b : Tag y n) : Tag (x*y) (m+n) := by
  constructor
  · rw [value_mulN,a.base,b.base,parity_add]
    simp [axis0]
  · rw [linear_mul,a.base,b.base,parity_add]
    simp [axis0,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,a.slope,b.slope]
    ring

theorem Tag.inv {x : F2} {n : ℤ} (a : Tag x n) : Tag x⁻¹ (-n) := by
  have h : valueN x*valueN x = 1 := by
    rw [a.base]
    rcases signs n with e|e <;> rw [e] <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide
  have hh : valueN x⁻¹ = valueN x := by
    rw [← one_mul (valueN x⁻¹),← h,mul_assoc,← value_mulN,mul_inv_cancel,neutral.base,mul_one]
  refine ⟨by rw [hh,a.base,parity_neg],?_⟩
  have e := linear_mul x x⁻¹
  rw [mul_inv_cancel,neutral.low,hh,a.base] at e
  have ht := congrArg (fun A : Mat => A 0 0) e
  simp [firstM,axis0,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,a.slope] at ht
  rw [parity_neg]
  rcases signs n with u|u <;> rw [u] at ht ⊢ <;> omega

theorem tag_gen (i k : ℤ) : Tag (generator i k) (rate i k) := by
  constructor
  · rw [gen_base,parity_rate]
  · rw [gen_linear,parity_rate]; rfl

def angle : Walk → ℤ
  | [] => 0
  | (i,d)::l => rate i (sign d)+angle l

theorem tag_word (w : Walk) : Tag (Y w) (angle w) := by
  induction w with
  | nil =>
    rw [show Y []=1 from map_one exchange]
    exact ⟨reads_one.base,reads_one.top⟩
  | cons p l ih =>
    obtain ⟨i,d⟩ := p
    rw [Y_cons,angle]
    exact (tag_gen _ _).mul ih

theorem tag_vertex {u : F2} {n : ℤ} (h : u ∈ H) (e : X u 0 0 = T (-n)) : Tag u n := by
  obtain ⟨m,_,he,v⟩ := vertex_data h
  have hm := T_inj (he.symm.trans e)
  rw [show n=m by omega]
  exact ⟨v.base,v.top⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
