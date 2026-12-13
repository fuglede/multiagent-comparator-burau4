import Proofs.CompassFlankEdges

/-! Unequal ratios at the two leading terms bound the loss to one degree. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

open ReflectionSupport

theorem coeff_high {x : R} {i : ℤ} (h : x.coeff i ≠ 0) : i ≤ high x := by
  have hh : (i : WithBot ℤ) ≤ x.degree := by
    rw [degree_eq]; exact Finset.le_sup (Finsupp.mem_support_iff.mpr h)
  obtain ⟨j,l,e,_⟩ := finite_ends (show x ≠ 0 by rintro rfl; simp at h)
  rw [e.hi,WithBot.coe_le_coe] at hh
  rwa [(measure e).1]

theorem top_high {x : R} {n a k : ℤ} (h : Top x n a k) : high x = n := by
  have hn : x.coeff n ≠ 0 := h.first.symm ▸ h.nz
  have e : x.degree ≤ (n:WithBot ℤ) := by
    rw [degree_eq]
    apply Finset.sup_le
    intro i hi
    apply WithBot.coe_le_coe.mpr
    by_contra! h'
    exact Finsupp.mem_support_iff.mp hi (h.above i h')
  obtain ⟨j,l,u,_⟩ := finite_ends (show x ≠ 0 by rintro rfl; simp at hn)
  rw [u.hi,WithBot.coe_le_coe] at e
  have := coeff_high hn
  rw [← (measure u).1] at e
  omega

theorem survive {x y : R} {n m a b k l : ℤ}
    (h : Top x n a k) (t : Top y m b l) (d : k ≠ l) :
    x+y ≠ 0 ∧ n-1 ≤ high (x+y) := by
  suffices hh : ∃ i, n-1 ≤ i ∧ (x+y).coeff i ≠ 0 by
    obtain ⟨i,hi,hu⟩ := hh
    exact ⟨by intro e; simp [e] at hu, hi.trans (coeff_high hu)⟩
  by_contra! hu
  rcases lt_trichotomy n m with hm|rfl|hm
  · have := hu m (by omega)
    simp [h.above m hm,t.first,t.nz] at this
  · have h₀ := hu n (by omega)
    have h₁ := hu (n-1) le_rfl
    simp [h.first,t.first] at h₀
    simp [h.second,t.second] at h₁
    apply mul_ne_zero h.nz (sub_ne_zero.mpr d)
    linear_combination h₁ - l*h₀
  · have := hu n (by omega)
    simp [t.above n hm,h.first,h.nz] at this

theorem width_mul {x y : R} (h : x ≠ 0) (t : y ≠ 0) :
    width (x*y) = width x + width y := by
  obtain ⟨_,_,a,_⟩ := finite_ends h
  obtain ⟨_,_,b,_⟩ := finite_ends t
  rw [(measure (a.mul b)).2.1,(measure a).2.1,(measure b).2.1]
  ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
