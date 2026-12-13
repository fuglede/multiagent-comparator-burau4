import Proofs.CompassVertexExtremal

/-! A constant list of unit runs winds around the boundary of the vertex. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


private theorem pair_loop {i : ℤ} (hi : i=1 ∨ i= -1) :
    Related (color false ^ i * color true ^ i) (loop ^ i) := by
  rcases hi with rfl|rfl
  · simp only [zpow_one]; exact related_self loop
  · refine ⟨(color false)⁻¹,H.inv_mem (color_mem _),?_⟩
    simp [loop,mul_assoc]

private theorem uniform {l : List Letter} {i : ℤ} (hl : Paired l) (h : ∀ j ∈ runs l, j=i) :
    ∃ n : ℕ, (runs l).sum = 2*(i*n) ∧ prod l = (color false ^ i * color true ^ i)^n := by
  induction hl with
  | nil => exact ⟨0,by simp [runs],by simp [prod_nil]⟩
  | @step l a b _ _ _ ih =>
    change ∀ j ∈ a::b::runs l, j=i at h
    obtain rfl : a=i := h a (by simp)
    obtain rfl : b=a := h b (by simp)
    obtain ⟨n,hs,he⟩ := ih (fun j hj => h j (by simp [hj]))
    refine ⟨n+1,?_,?_⟩
    · change (b::b::runs l).sum = _
      rw [List.sum_cons,List.sum_cons,hs,Nat.cast_add,Nat.cast_one]
      ring
    · rw [prod_cons,prod_cons,he,pow_succ',mul_assoc]

theorem powers {l : List Letter} (hl : Paired l)
    (h : (∀ j ∈ runs l, j=1) ∨ ∀ j ∈ runs l, j= -1) :
    ∃ n : ℤ, (runs l).sum = 2*n ∧ Related (prod l) (loop^n) := by
  obtain ⟨i,hi,hu⟩ : ∃ i : ℤ, (i=1 ∨ i= -1) ∧ ∀ j ∈ runs l, j=i := by
    rcases h with h|h
    · exact ⟨1,.inl rfl,h⟩
    · exact ⟨-1,.inr rfl,h⟩
  obtain ⟨n,hs,he⟩ := uniform hl hu
  obtain ⟨x,hx,hp⟩ := pair_loop hi
  change _ = MulAut.conj x (loop^i) at hp
  refine ⟨_,hs,x,hx,?_⟩
  rw [he,hp,← map_pow,zpow_mul,zpow_natCast,MulAut.conj_apply]

end
end Burau4.Compass.Signal.Band.Spectrum
