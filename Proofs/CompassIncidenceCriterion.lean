import Proofs.CompassIncidenceTrim

/-! Equivalence with a bounded descent test on two entries of each reduced outer word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


theorem hit_word {x : F2} (hx : hit x) : ∃ w, FreeGroup.IsReduced w ∧ x = Y w := by
  obtain ⟨w,k,hr,rfl⟩ := all_coordinates x
  have he := hit_base hx
  rw [V_mul,word_base,one_mul] at he
  have hb := (bottom_row k).1
  unfold bottom powerB at hb
  rw [he] at hb
  simp at hb
  exact ⟨w,hr,by rw [← hb,zpow_zero,mul_one]⟩

theorem bad_of_hit {x : F2} (hx : hit x) (hn : x ∉ H) : ∃ w, Bad w := by
  obtain ⟨w,hr,rfl⟩ := hit_word hx
  exact ⟨w,hr,fun he => hn ((mem_iff hr).mpr he),(accepts_iff _).mpr (.start hx)⟩

theorem bad_certificate {w : Walk} (h : Bad w) :
    testBraid (Y w) ≠ 1 ∧ rho (testBraid (Y w)) = 1 :=
  witness (fun hu => h.2.1 ((mem_iff h.1).mp hu)) h.2.2

theorem faithful_iff_outer :
    Function.Injective rho ↔ ∀ w : Walk, Outer w → ¬ accepts (vec (Y w)) := by
  constructor
  · intro h w hw he
    obtain ⟨a,b⟩ := bad_certificate (w := w) ⟨hw.reduced,hw.off,he⟩
    exact a (h (b.trans (map_one rho).symm))
  · intro h
    apply faithful_iff_cut.mpr
    intro x hx
    by_contra hn
    obtain ⟨_,hb⟩ := bad_of_hit hx hn
    obtain ⟨w,hw,ha,_⟩ := trim hb
    exact h w hw ha

theorem unfaithful_iff_outer :
    (∃ b : Braid, b ≠ 1 ∧ rho b = 1) ↔ ∃ w : Walk, Outer w ∧ accepts (vec (Y w)) := by
  constructor
  · rintro ⟨b,hb,h⟩
    by_contra! hn
    exact hb (faithful_iff_outer.mpr hn (h.trans (map_one rho).symm))
  · rintro ⟨w,hw,ha⟩
    exact ⟨_,bad_certificate (w := w) ⟨hw.reduced,hw.off,ha⟩⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
