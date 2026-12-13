import Proofs.CompassPoleCircle

/-! Finite possibilities for a missing normalized matrix, independent of the intervening length. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def pack (A B : Cusp.M) (p : Bool × Cusp.M) :=
  let v := code A B p
  (v.1,upper v.2,clip (radiusN (A 0 0 - B 0 0)) v.2.re)

theorem pack_inj {x y : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    (hx : external x m) (hy : external y n) :
    Set.InjOn (pack (Z x m) (Z y n)) (fillings x y) := by
  intro p hp q hq h
  have a := code_norm tx ty hp
  have b := code_norm tx ty hq
  have ht := radius_bound (code (Z x m) (Z y n) p).2
  have hu := radius_bound (code (Z x m) (Z y n) q).2
  rw [radiusN,a] at ht
  rw [radiusN,b] at hu
  simp only [pack,Prod.mk.injEq] at h
  exact code_inj tx ty hx hy hp hq
    (Prod.ext h.1 (circle_inj (a.trans b.symm) (clip_inj ht hu h.2.2) h.2.1))

theorem filling_bound {x y : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    (hx : external x m) (hy : external y n) :
    (fillings x y).Finite ∧ (fillings x y).ncard ≤
      4*(2*radiusN (Z x m 0 0 - Z y n 0 0)+1) := by
  have h := pack_inj tx ty hx hy
  have f : Set.MapsTo (pack (Z x m) (Z y n)) (fillings x y) Set.univ :=
    fun _ _ => Set.mem_univ _
  refine ⟨Set.Finite.of_injOn f h Set.finite_univ,?_⟩
  apply (Set.ncard_le_ncard_of_injOn _ f h Set.finite_univ).trans
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  exact le_of_eq (by ring)

theorem filling_matrices {x y : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    (hx : external x m) (hy : external y n) :
    ∃ S : Set Cusp.M, S.Finite ∧ S.ncard ≤ 4*(2*radiusN (Z x m 0 0 - Z y n 0 0)+1) ∧
      ∀ u k, u ∈ H → Index u k → accepts (vec (x⁻¹*u*y)) → Z u k ∈ S := by
  obtain ⟨f,h⟩ := filling_bound tx ty hx hy
  refine ⟨Prod.snd '' (fillings x y),f.image _,(Set.ncard_image_le f).trans h,?_⟩
  intro u k hu e a
  rw [mul_assoc] at a
  exact ⟨_,⟨u,k,hu,e,a,rfl⟩,rfl⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
