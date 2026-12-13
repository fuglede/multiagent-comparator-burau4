import Proofs.CompassIncidenceOriented

/-! Products with separated adjacent levels, including arbitrary changes of direction. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open NormalizedReflectionFrame

/-- Left index, followed by the word. Only the rightmost level is restricted in this definition. -/
inductive Separated : ℤ → F2 → Prop
  | start {i k : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : 3 ≤ |k|) :
      Separated i (generator i k)
  | prepend {i j k : ℤ} {x : F2} (tail : Separated j x) (hj : 3 ≤ |i-j|) (hk : 3 ≤ |k|) :
      Separated i (generator i k*x)

theorem Separated.split {x : F2} {i : ℤ} (h : Separated i x) :
    ∃ (k : ℤ) (y : F2), 3 ≤ |k| ∧ Col.Oriented y ∧ x = crossGen^(-i)*(axisGen^k*y) := by
  induction h with
  | @start j k hi ho hk =>
    exact ⟨k,_,hk,Col.start_oriented hi ho,mul_assoc _ _ _⟩
  | @prepend i j k x _ hj hk ih =>
    obtain ⟨m,y,hm,e,rfl⟩ := ih
    refine ⟨k,_,hk,e.more hj hm,?_⟩
    rw [generator,sub_eq_add_neg,zpow_add]
    simp only [mul_assoc]

theorem Separated.reject {i : ℤ} {x : F2} (h : Separated i x) (hi : i ≠ 0) (ho : i ≠ 1) :
    ¬ accepts (vec x) := by
  obtain ⟨_,_,hk,e,rfl⟩ := h.split
  exact e.reject hi ho hk

theorem Separated.no_hit {i : ℤ} {x u v : F2} (h : Separated i x) (hi : i ≠ 0) (ho : i ≠ 1)
    (hu : u ∈ H) (hv : v ∈ H) : ¬ hit (u*x*v) :=
  fun e => h.reject hi ho ((accepts_both hu hv x).mp ((accepts_iff _).mpr (.start e)))

theorem Separated.distinct {i : ℤ} {x u v w : F2} (h : Separated i x)
    (hi : i ≠ 0) (ho : i ≠ 1) (hu : u ∈ H) (hv : v ∈ H) (hw : w ∈ H) :
    rho (foldFree (u*x*v)) ≠ rho (foldFree w) := by
  intro e
  apply h.no_hit hi ho hu hv
  rw [hit,cut,rho_eq.mpr e]
  exact hit_mem hw

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
