import Proofs.CompassPoleSix

/-! Exclusion of three arbitrary outside powers of the same absolute size. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem triple_exclude {i j r k l m : ℤ} (a : Costs i) (b : Costs j) (c : Costs r)
    (hk : k ≠ 0) (hl : Signed k l) (hm : Signed k m) :
    ¬ accepts (vec (triple i k j l r m)) := by
  intro t
  have p := triple_pattern a b c hk hl hm (spelled i k j l r m) t
  obtain ⟨e,q⟩ := inner_parity hk hl hm p t
  have h := triple_test t
  rcases p with ⟨u,v,w,rfl,rfl⟩|⟨u,v,w,rfl,rfl⟩|⟨u,v,w,rfl,rfl⟩
  · have he : (i=3 ∧ j= -2 ∧ r= -3) ∨ (i= -2 ∧ j=3 ∧ r=4) := by
      unfold Near at u v; unfold Far at w; omega
    obtain ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ := he
    · exact (back_far e).1 h
    · exact (back_far e).2 h
  · have he : (i=3 ∧ j=4 ∧ r=3) ∨ (i= -2 ∧ j= -3 ∧ r= -2) := by
      unfold Near at u w; unfold Far at v; omega
    obtain ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ := he
    · exact (middle_far e).1 h
    · exact (middle_far e).2 h
  · have he : (i=4 ∧ j=3 ∧ r= -2) ∨ (i= -3 ∧ j= -2 ∧ r=3) := by
      unfold Far at u; unfold Near at v w; omega
    obtain ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ := he
    · apply (front_far (show parity (-k)= -1 by rw [parity_neg,e])).1
      simpa only [neg_neg] using h
    · apply (front_far (show parity (-k)= -1 by rw [parity_neg,e])).2
      simpa only [neg_neg] using h

theorem three_powers {i j r k l m : ℤ} {u v : F2}
    (hi : i ≠ 0) (hi' : i ≠ 1) (hj : j ≠ 0) (hj' : j ≠ 1) (hr : r ≠ 0) (hr' : r ≠ 1)
    (hk : k ≠ 0) (hl : Signed k l) (hm : Signed k m) (hu : u ∈ H) (hv : v ∈ H) :
    ¬ accepts (vec (u*(generator i k*generator j l*generator r m)*v)) := by
  rw [accepts_both hu hv,mul_assoc]
  exact triple_exclude (costs hi hi') (costs hj hj') (costs hr hr') hk hl hm

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
