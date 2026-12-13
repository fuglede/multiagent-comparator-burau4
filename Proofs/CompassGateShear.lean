import Proofs.CompassGateRetraction

/-! The retraction is unchanged by the shear fixing H. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem shear_base (x : F2) : V (shear 1 x) = V x := by
  have t := congrArg value (shear_matrix x)
  have e : value stretch = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stretch,value,mom_t,m_zero]
  rw [value_mul,value_mul,e,mul_one,one_mul] at t
  exact t

theorem keeps_some {x : F2} (e : V x=1) : ∃ u, Keeps x u := by
  obtain ⟨w,j,_,rfl⟩ := all_coordinates x
  rw [V_mul,word_base,one_mul] at e
  have b := (bottom_row j).1
  unfold bottom powerB at b
  rw [e] at b
  simp at b
  rw [← b,zpow_zero,mul_one]
  exact ⟨_,_,schreier_word w,rfl⟩

theorem inside {i : ℤ} (h : i=0 ∨ i=1) : generator i (-1) ∈ H := by
  have t := (inside_letter h true).2
  rw [Y_cons,show Y []=1 from map_one exchange,mul_one] at t
  exact t

theorem gen_keep (i : ℤ) :
    Keeps (shear 1 (schreier (FreeGroup.of i))) (erase (FreeGroup.of i)) := by
  rw [schreier,erase,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  split
  next h =>
    rw [(fixed_iff _).mpr (inside h)]
    exact Keeps.vertex (inside h)
  next h =>
    have t : Keeps (generator i (-1)) 1 :=
      ⟨FreeGroup.of i,FreeGroup.lift_apply_of,by simp [erase,h]⟩
    obtain ⟨u,a⟩ := keeps_some (x := (shear 1 (crossGen^i))⁻¹ * crossGen^i) (by
      rw [V_mul,← map_inv,shear_base,← V_mul,inv_mul_cancel,V_one])
    have b := (a.mul t).mul a.inv
    rw [mul_one,mul_inv_cancel] at b
    suffices he : shear 1 (generator i (-1)) =
        (shear 1 (crossGen^i))⁻¹ * crossGen^i * generator i (-1) *
        ((shear 1 (crossGen^i))⁻¹ * crossGen^i)⁻¹ by rwa [he]
    simp only [generator,zpow_neg,map_mul,map_inv,map_zpow,shear_a]
    group


theorem Keeps.shear {x u : F2} (h : Keeps x u) : Keeps (Band.shear 1 x) u := by
  obtain ⟨g,rfl,rfl⟩ := h
  induction g using FreeGroup.induction_on with
  | one => rw [map_one,map_one,map_one]; exact Keeps.one
  | of i => exact gen_keep i
  | inv_of i ih => rw [map_inv,map_inv,map_inv]; exact ih.inv
  | mul x y a b => rw [map_mul,map_mul,map_mul]; exact a.mul b

theorem Keeps.mem {x u : F2} (h : Keeps x u) : u ∈ H := by
  obtain ⟨g,rfl,rfl⟩ := h
  induction g using FreeGroup.induction_on with
  | one => rw [map_one]; exact H.one_mem
  | of i =>
    rw [erase,FreeGroup.lift_apply_of]
    split
    next h => exact inside h
    exact H.one_mem
  | inv_of i ih => rw [map_inv]; exact H.inv_mem ih
  | mul x y a b => rw [map_mul]; exact H.mul_mem a b
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
