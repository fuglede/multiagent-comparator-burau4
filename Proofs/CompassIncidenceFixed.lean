import Proofs.CompassVertexDecode

/-! Schreier coordinates for the fixed subgroup of the integral shear. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


theorem slide_reduced (m r : ℤ) (w : Walk) :
    FreeGroup.IsReduced (slide m r w) ↔ FreeGroup.IsReduced w := by
  induction w generalizing r with
  | nil => exact Iff.rfl
  | cons p w ih =>
    cases w with
    | nil => obtain ⟨i,_|_⟩ := p <;> simp [slide,FreeGroup.IsReduced]
    | cons q w =>
      obtain ⟨i,_|_⟩ := p <;> obtain ⟨j,_|_⟩ := q
      all_goals simp only [slide,FreeGroup.isReduced_cons_cons] at ih ⊢
      all_goals simp [ih]
      · intro _; simpa using ih (r-m)
      · intro _; simpa using ih (r+m)

theorem standard (x : F2) :
    ∃ (w : Walk) (k : ℤ), FreeGroup.IsReduced w ∧ x = plain w * axisGen^k := by
  obtain ⟨u,i,he⟩ := collect x 0
  rw [zpow_zero,one_mul] at he
  let v := u.toWord
  let r := 2*(count v).a
  have hh := slide_eq 0 r (label v)
  rw [shear_zero,MonoidHom.id_apply,zero_mul,add_zero] at hh
  refine ⟨slide 0 r (label v),r+i,(slide_reduced _ _ _).mpr
    ((label_reduced _).mpr FreeGroup.isReduced_toWord),?_⟩
  have hp := plain_eq v
  rw [show FreeGroup.mk v = u from FreeGroup.mk_toWord] at hp
  rw [he,hp,hh,mul_assoc,zpow_add]

def countA : F2 →* Multiplicative ℤ :=
  FreeGroup.lift fun d => Multiplicative.ofAdd (if d then 0 else 1)

theorem count_plain (v : Walk) : countA (plain v) = 1 := by
  induction v with
  | nil => exact map_one _
  | cons p v ih =>
    have hb : countA crossGen = 1 := FreeGroup.lift_apply_of
    obtain ⟨i,_|_⟩ := p <;> simp [plain,hb,ih]

theorem standard_eq {u v : Walk} {i j : ℤ} (hu : FreeGroup.IsReduced u)
    (hv : FreeGroup.IsReduced v) (he : plain u * axisGen^i = plain v * axisGen^j) :
    u = v ∧ i = j := by
  have ha : countA axisGen = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
  have ht := congrArg (fun y => (countA y).toAdd) he
  simp [count_plain,ha] at ht
  subst j
  exact ⟨plain_inj hu hv (mul_right_cancel he),rfl⟩



theorem fixed_plain (w : Walk) (he : slide 1 0 w = w) (hh : heightSum w = 0) :
    plain w ∈ H := by
  match w with
  | [] => exact H.one_mem
  | (i,false)::l => simp [slide] at he
  | [(i,true)] => simp [heightSum] at hh
  | (i,true)::(j,true)::l => simp [slide] at he
  | (i,true)::(j,false)::l =>
    simp [slide] at he
    simp [heightSum] at hh
    have hu := fixed_plain l he hh
    have hb : crossGen⁻¹ * axisGen^(i + -j) * crossGen ∈ H := by
      have ht := H.zpow_mem (color_mem true) (-(i + -j))
      rwa [color_true,neg_neg,generator,zpow_neg_one,zpow_one] at ht
    have a : axisGen ∈ H := color_mem false
    have h := H.mul_mem (H.zpow_mem a (-i)) (H.mul_mem hb
      (H.mul_mem (H.zpow_mem a j) hu))
    simpa only [plain,zpow_add,mul_assoc] using h

theorem mem_of_fixed {x : F2} (h : shear 1 x = x) : x ∈ H := by
  obtain ⟨w,k,hw,rfl⟩ := standard x
  have he := slide_eq 1 0 w
  rw [zpow_zero,one_mul,one_mul,zero_add] at he
  rw [map_mul,map_zpow,shear_a,he,mul_assoc,← zpow_add] at h
  obtain ⟨e,ht⟩ := standard_eq ((slide_reduced _ _ _).mpr hw) hw h
  exact H.mul_mem (fixed_plain w e (by omega)) (H.zpow_mem (color_mem false) k)

theorem fixes_color (d : Bool) : shear 1 (color d) = color d := by
  cases d
  · exact shear_a _
  · simp [color,generator,shear_b,shear_a,mul_assoc]

theorem fixed_iff (x : F2) : shear 1 x = x ↔ x ∈ H := by
  refine ⟨mem_of_fixed,fun h => ?_⟩
  obtain ⟨l,rfl⟩ := represent h
  induction l with
  | nil => exact map_one _
  | cons p l ih =>
    obtain ⟨d,k⟩ := p
    rw [prod_cons,map_mul,map_zpow,fixes_color,ih (prod_mem _)]
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
