import Proofs.CompassIncidenceBridge

/-! A restriction on both possible labels, independent of the intervening length. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


theorem matched_test {i k m n : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (h : passes (bridge i i k (-k) m n)) : obstruction i m n = 0 := by
  have hn : 2*k*penalty i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hk) (mul_ne_zero hi (sub_ne_zero.mpr ho))
  have hb : (bridge i i k (-k) m n).b = 0 := by
    simp [bridge,combine,entry,innerStats]
  have e := h.2
  rw [hb,mul_zero,zero_dvd_iff,matched] at e
  exact (mul_eq_zero.mp e).resolve_left hn

theorem reflected_test {i k m n : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (h : passes (bridge i (1-i) k (-k) m n)) :
    4*(2*i-1) ∣ obstruction (1-i) m n+(2-11*k)*(2*i-1) := by
  have hn : 2*k*penalty i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hk) (mul_ne_zero hi (sub_ne_zero.mpr ho))
  obtain ⟨d,e⟩ := h.2
  rw [(reflected i k m n).1,(reflected i k m n).2] at e
  exact ⟨d,mul_left_cancel₀ hn (e.trans (by ring))⟩

theorem location {i j k m n : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (h : passes (bridge i j k (-k) m n)) :
    (2*i-1) ∣ 9*(m-n) := by
  rcases pairing hk h with rfl|rfl
  · have e := matched_test hi ho hk h
    unfold obstruction at e
    exact ⟨-2*(m+n),by linear_combination e⟩
  · obtain ⟨d,e⟩ := reflected_test hi ho hk h
    unfold obstruction at e
    exact ⟨4*d+2*(m+n)-(2-11*k),by linear_combination e⟩

theorem bridge_location {u : F2} (hu : u ∈ H) :
    ∃ r : ℤ, X u 0 0 = T (-r) ∧ ∀ i j k : ℤ, i ≠ 0 → i ≠ 1 → k ≠ 0 →
      accepts (vec (generator i k*u*generator j (-k))) →
      (j = i ∨ j = 1-i) ∧ (2*i-1) ∣ 9*r := by
  obtain ⟨m,n,e⟩ := inner_correct hu
  obtain ⟨p,q,t,_,_,_,_⟩ := (vertex_of_mem hu).data
  refine ⟨m-n,?_,?_⟩
  · have he := e.top
    simp [D,slope,t,Seven.mom_t,innerStats] at he
    rw [t,show -p+q = -(m-n) by omega]
  intro i j k hi ho hk ha
  have h := bridge_test e ha
  exact ⟨pairing hk h,location hi ho hk h⟩

theorem reflected_gap {i k : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (h : accepts (vec (generator i k*generator (1-i) (-k)))) : k % 4 = 2 := by
  have e : passes (bridge i (1-i) k (-k) 0 0) := by
    apply bridge_test (u := 1) (by exact correct_one)
    rwa [mul_one]
  obtain ⟨d,f⟩ := reflected_test hi ho hk e
  simp only [obstruction,sub_zero,add_zero,mul_zero,zero_add] at f
  have he : 2-11*k = 4*d := by
    apply mul_right_cancel₀ (show 2*i-1 ≠ 0 by omega)
    rw [f]; ring
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
