import Proofs.CompassPolePartition

/-! With three equal magnitudes the levels are confined to four values, even with arbitrary fillers. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def Pattern (i k j l r m : ℤ) :=
  (Near i ∧ Near j ∧ Far r ∧ l=k ∧ m= -k) ∨
  (Near i ∧ Far j ∧ Near r ∧ l= -k ∧ m=k) ∨
  (Far i ∧ Near j ∧ Near r ∧ l= -k ∧ m= -k)

theorem split_three {i j r k : ℤ} (a : Costs i) (b : Costs j) (c : Costs r)
    (hk : k ≠ 0) (h : Splits [scale k * spanN i, scale k * spanN j, scale k * spanN r] 0) :
    Triangle i j r := by
  let s := scale k
  have hs : 0 < s := scale_pos hk
  have hi := mul_pos hs a.1
  have hj := mul_pos hs b.1
  have hr := mul_pos hs c.1
  simp only [Splits] at h
  have e : s*spanN i+s*spanN j=s*spanN r ∨ s*spanN j+s*spanN r=s*spanN i ∨
      s*spanN r+s*spanN i=s*spanN j := by
    unfold s at *
    omega
  simp only [← mul_add,mul_right_inj' (ne_of_gt hs)] at e
  exact e

theorem triple_pattern {x : F2} {i j r k l m : ℤ}
    (a : Costs i) (b : Costs j) (c : Costs r)
    (hk : k ≠ 0) (hl : Signed k l) (hm : Signed k m)
    (h : Spells [(i,k),(j,l),(r,m)] x) (t : accepts (vec x)) :
    Pattern i k j l r m := by
  have hu : Allows k [(i,k),(j,l),(r,m)] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> simp [parity_eq hl,parity_eq hm]
  obtain ⟨p,q⟩ := partition h hu t
  simp only [weights,List.map_cons,List.map_nil,tone_gen i (show Signed k k from .inl rfl),
    tone_gen j hl,tone_gen r hm] at q
  have z := split_three a b c hk q
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at p
  rcases hl with rfl|rfl <;> rcases hm with rfl|rfl
  · rw [← mul_add,← mul_add] at p
    have := (mul_eq_zero.mp p).resolve_left hk
    have := a.pos; have := b.pos; have := c.pos; omega
  · left
    have e : penalty i + penalty j = penalty r := by
      apply mul_left_cancel₀ hk; linear_combination p
    obtain ⟨u,v,w⟩ := triangle_cost a b c z e
    exact ⟨u,v,w,rfl,rfl⟩
  · right; left
    have e : penalty i + penalty r = penalty j := by
      apply mul_left_cancel₀ hk; linear_combination p
    have zz : Triangle i r j := by unfold Triangle at *; omega
    obtain ⟨u,v,w⟩ := triangle_cost a c b zz e
    exact ⟨u,w,v,rfl,rfl⟩
  · right; right
    have e : penalty j + penalty r = penalty i := by
      apply mul_left_cancel₀ hk; linear_combination -p
    have zz : Triangle j r i := by unfold Triangle at *; omega
    obtain ⟨u,v,w⟩ := triangle_cost b c a zz e
    exact ⟨w,u,v,rfl,rfl⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
