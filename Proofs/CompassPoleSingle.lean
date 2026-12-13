import Proofs.CompassPoleOutside

/-! One intervening vertex power and equal outer magnitudes. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem single_stats {d : ℤ} (hd : d=0 ∨ d=1) (l : ℤ) :
    ∃ m n, Correct (generator d l) (innerStats m n) ∧ m+n=l ∧ Signed l (m-n) := by
  rcases hd with rfl|rfl
  · refine ⟨l,0,?_,by simp, .inl (by simp)⟩
    simpa [innerStats,entry,bias,penalty] using correct_gen 0 l
  · refine ⟨0,l,?_,by simp,.inr (by simp)⟩
    simpa [innerStats,entry,bias,penalty] using correct_gen 1 l

theorem single_reflect {i j d k l : ℤ}
    (hi : i ≠ 0) (ho : i ≠ 1) (hd : d=0 ∨ d=1) (hk : k ≠ 0) (hl : l ≠ 0)
    (a : accepts (vec (generator i k*generator d l*generator j (-k)))) :
    j = 1-i ∧ (2*i-1) ∣ 9*l ∧
      ∃ M, Signed l M ∧ 4*(2*i-1) ∣ 9*M+(2-11*k-2*l)*(2*i-1) := by
  obtain ⟨m,n,e,u,v⟩ := single_stats hd l
  have t := bridge_test e a
  have h := location hi ho hk t
  rcases pairing hk t with rfl|rfl
  · have g := matched_test hi ho hk t
    rw [obstruction,u] at g
    exfalso
    rcases v with v|v
    · have h : (9+2*(2*j-1))*l = 0 := by linear_combination g-9*v
      have := (mul_eq_zero.mp h).resolve_right hl
      omega
    · have h : (-9+2*(2*j-1))*l = 0 := by linear_combination g-9*v
      have := (mul_eq_zero.mp h).resolve_right hl
      omega
  · refine ⟨rfl,?_,m-n,v,?_⟩
    · rcases v with v|v <;> simpa [v] using h
    · obtain ⟨r,hr⟩ := reflected_test hi ho hk t
      rw [obstruction,u] at hr
      exact ⟨r, by linear_combination hr⟩

theorem odd_reflect {i k l M : ℤ} (u : Signed k l) (v : Signed l M)
    (h : 4*(2*i-1) ∣ 9*M+(2-11*k-2*l)*(2*i-1)) : parity k = -1 := by
  obtain ⟨r,e⟩ := h
  unfold parity
  split
  · next h =>
      obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero h
      rcases v with rfl|rfl <;> rcases u with rfl|rfl <;> rw [ht] at e <;> ring_nf at e <;> omega
  · rfl

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
