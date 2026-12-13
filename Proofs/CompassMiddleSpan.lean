import Proofs.CompassMiddlePlateau

/-! Two distinct short lags in a support of size at most three bound its total width. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {f : R}

theorem lag_pair (k : ℤ) (e : (sq f).coeff k≠0) :
    ∃ i ∈ f.coeff.support, ∃ j ∈ f.coeff.support, i-j=k := by
  by_contra! h
  apply e
  rw [sq,AddMonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  dsimp only
  apply ite_eq_right
  have t := h i hi (-j) (by simpa using hj)
  omega

theorem three_span (s : Finset ℤ) (c : s.card≤3)
    {i j k l : ℤ} (a : i∈s) (b : j∈s) (d : k∈s) (e : l∈s) (u : i-j=1) (v : k-l=2) :
    ∀ h ∈ s, ∀ n ∈ s, h-n≤3 := by
  have sub : ({i,j,k,l} : Finset ℤ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have w := (Finset.card_le_card sub).trans c
  have p : k≠l := by omega
  have q : i≠j := by omega
  rw [Finset.card_insert_eq_ite,Finset.card_insert_eq_ite,Finset.card_pair p] at w
  simp only [Finset.mem_insert,Finset.mem_singleton] at w
  have z : i=k ∨ i=l ∨ j=k ∨ j=l := by split_ifs at w <;> omega
  have eq := Finset.eq_of_subset_of_card_le sub (c.trans (by
    rw [Finset.card_insert_eq_ite,Finset.card_insert_eq_ite,Finset.card_pair p]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    split_ifs <;> omega))
  rw [← eq]
  intro h hm n nm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm nm
  omega

theorem span (c : (sq f).coeff 0=3) (a : (sq f).coeff 1≠0) (b : (sq f).coeff 2≠0) :
    width f≤3 := by
  obtain ⟨i,hi,j,hj,u⟩ := lag_pair 1 a
  obtain ⟨k,hk,l,hl,v⟩ := lag_pair 2 b
  have := card_bound f
  obtain ⟨h,n,t,_⟩ := finite_ends (show f≠0 by intro z; simp [z,sq] at a)
  obtain ⟨r,s,_⟩ := extreme_support t
  have e := three_span _ (by omega) hi hj hk hl u v h r (-n) s
  rw [(measure t).2.1]
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
