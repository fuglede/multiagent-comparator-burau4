import Proofs.CompassIncidenceLast

/-! Return to the free group, allowing either sign of every crossing run. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

def Oriented (x : F2) := Both (ofWord x) ∨ Both (swap (ofWord x))

theorem initial_both {n : ℕ} (hn : 0 < n) : Both (run n seed) := by
  have a : Ready (run n seed) := ⟨_,initial hn,seed_cases hn⟩
  exact ⟨a,by rw [dual_run,show dual seed = seed by simp [seed,dual]]; exact a⟩

theorem signs {j : ℤ} (hj : j ≠ 0) (ho : j ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (j = n+1 ∨ j = -(n:ℤ)) := by
  by_cases h : j < 0
  · exact ⟨(-j).toNat,by omega,.inr (by omega)⟩
  · exact ⟨(j-1).toNat,by omega,.inl (by omega)⟩

theorem start_oriented {j : ℤ} (hj : j ≠ 0) (ho : j ≠ 1) :
    Oriented (crossGen^j) := by
  obtain ⟨n,h,rfl|rfl⟩ := signs hj ho
  · left; rw [first_run]; exact initial_both h
  · right; rw [rev_run]; exact initial_both h

theorem Oriented.select {x : F2} (a : Oriented x) (k : ℤ) :
    ∃ v, Both v ∧ ∃ d, ofWord (axisGen^k*x) = pivot d k v ∧
      swap (ofWord (axisGen^k*x)) = pivot (!d) (-k) v := by
  rcases a with a|a
  · exact ⟨_,a,false,axis _ _,flip_axis _ _⟩
  · exact ⟨_,a,true,axis _ _,flip_axis _ _⟩

theorem Oriented.more {x : F2} {j k : ℤ} (a : Oriented x) (hj : 3 ≤ |j|) (hk : 3 ≤ |k|) :
    Oriented (crossGen^j*(axisGen^k*x)) := by
  obtain ⟨v,e,d,p,q⟩ := a.select k
  rw [abs_eq_max_neg] at hj
  by_cases h : j < 0
  · right
    obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, 3 ≤ n ∧ j = -(n:ℤ) := ⟨(-j).toNat,by omega,by omega⟩
    rw [backward,q]
    exact e.block _ (by rwa [abs_neg]) hn
  · left
    obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, 3 ≤ n ∧ j = (n:ℤ) := ⟨j.toNat,by omega,by omega⟩
    rw [forward,p]
    exact e.block _ hk hn

theorem Oriented.reject {x : F2} {i k : ℤ} (a : Oriented x) (hi : i ≠ 0)
    (ho : i ≠ 1) (hk : 3 ≤ |k|) :
    ¬ accepts (vec (crossGen^(-i)*(axisGen^k*x))) := by
  obtain ⟨v,e,d,p,q⟩ := a.select k
  rw [accepts_iff]
  obtain ⟨n,h,rfl|rfl⟩ := signs hi ho
  · have u : swap (ofWord (crossGen^(-((n:ℤ)+1))*(axisGen^k*x))) =
        step (run n (pivot (!d) (-k) v)) := by
      rw [← Nat.cast_succ,backward,q,run_succ]
    have w := congrArg (fun r => r.swap.pair) u
    change vec _ = mirror _ at w
    rw [w,reach_mirror]
    exact e.reject _ h (by rwa [abs_neg])
  · rw [neg_neg]
    change ¬ Reach (ofWord _).pair
    rw [forward,p]
    exact e.reject _ h hk

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
