import Proofs.CompassModesRelay

/-! Detect any admissible path even modulo arbitrary trailing powers of the second generator. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

open Gate NormalizedReflectionFrame

inductive Path : ℤ → ℤ → ℤ → F2 → Prop
  | start (i : ℤ) {k : ℤ} (nz : k≠0) (m : 4 ∣ k) : Path i i k (generator i k)
  | more {i j r k l : ℤ} {x : F2} (tail : Path j r l x)
      (step : |i-j|=2 ∨ 4≤|i-j|) (turn : |i-j|=2 → |j-r|=2 → i=r)
      (nz : k≠0) (m : 4 ∣ k) : Path i j k (generator i k*x)

variable {i j r k l : ℤ} {x : F2}

theorem size (nz : k≠0) (m : 4 ∣ k) : 4≤k.natAbs ∧ 4 ∣ k.natAbs := by
  by_cases h : k<0 <;> omega

theorem Path.front (h : Path i j k x) :
    Relay (power k (i-j)) (frontCol i k x) := by
  induction h with
  | @start i k nz m =>
    rw [Balance.first_col]
    exact (initial (size nz m).1 (size nz m).2).relay _
  | @more i j r k l x _ s t nz m ih =>
    rw [more_col i j k l]
    exact ih.advance (size nz m).1 (size nz m).2 _ (by rwa [abs_power]) (turn_power _ _ _ _ _ t)

theorem Path.off_axis (h : Path i j k x) (t : ℤ) :
    rho (foldFree x) ≠ rho (foldFree (crossGen^t)) := by
  intro e
  have b := output_equal (x:=crossGen^i*x) (y:=crossGen^(i+t))
    (by rw [zpow_add,map_mul,map_mul,map_mul,map_mul,e])
  obtain ⟨_,_,a⟩ := h.front.bounds
  have z := a.x.ne
  unfold output at b
  rw [map_zpow,exchange_b] at b
  unfold frontCol look at z
  rw [b] at z
  split at z <;> simp [tailCol,axis_matrix,diagonalStep,Col.swap,-map_mul,-map_zpow] at z

theorem Path.detect (h : Path i j k x) : rho (foldFree x) ≠ 1 := by
  simpa using h.off_axis 0

theorem Path.add_power (h : Path i j k x) (nz : l+k≠0) (m : 4 ∣ l+k) :
    Path i j (l+k) (generator i l*x) := by
  have e : generator i l*generator i k=generator i (l+k) := by
    simp only [generator,zpow_add,zpow_neg]
    group
  cases h with
  | start i _ _ => rw [e]; exact .start _ nz m
  | more a b c _ _ => rw [← mul_assoc,e]; exact a.more b c nz m

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
