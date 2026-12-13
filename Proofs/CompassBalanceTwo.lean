import Proofs.CompassBalanceFall

/-! Control of the first column in either crossing direction at distance two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {i j k : ℤ} {x : F2}

theorem Control.initial (t : |i|=2) : Control (view i (crossGen^i)) := by
  rw [abs_eq_max_neg] at t
  rcases show i = (0:ℕ)+1+1 ∨ i= -((2:ℕ):ℤ) by omega with rfl|rfl
  · rw [view,ite_eq_right (by decide),show ((0:ℕ):ℤ)+1 = ((1:ℕ):ℤ) by decide,first_run]
    exact initial_one
  rw [view,ite_eq_left (by decide),rev_run]
  exact initial_two

theorem Control.advance (s : Control (view i x)) (e : Crest.flip i j=true)
    (hj : |j|=2) (hk : k≠0) (t : 2 ∣ k) :
    Control (view j (crossGen^j*(axisGen^k*x))) := by
  have ht : 2 ∣ power j k := by unfold power; split <;> simp [t]
  have hu : power j k ≠ 0 := by unfold power; split <;> simp [hk]
  rw [abs_eq_max_neg] at hj
  rw [Crest.read,e,show j.natAbs=2 by omega,run_succ,run_succ,run_zero]
  exact s.switch hu ht

theorem Control.ne (s : Control (view i x)) : X x 2 0 ≠ 0 := by
  obtain ⟨_,_,f,_⟩ := s.bound
  have t := (f.c.peak f.ne).ne
  unfold view at t
  split at t <;> exact t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
