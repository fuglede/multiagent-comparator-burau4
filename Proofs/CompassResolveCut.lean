import Proofs.CompassResolveDecode

/-! Compare two independent paths even with a new leading power and arbitrary terminal translations. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

open NormalizedReflectionFrame
variable {q t : Modulus} {i j r k l m : ℤ} {x y : F2}

theorem extend (a : Parsed x) (t : Tail i x) (b : Parsed y)
    (e : output (generator i k*x)=output y) : generator i k*x=y := by
  by_cases z : k=0
  · simp [z,generator] at e ⊢
    exact a.decode b e
  have h := t.quiet z
  cases b with
  | one => exact (distinct h.1 e).elim
  | @cons y j l s u v =>
    obtain ⟨rfl,_⟩ := identify v h e
    obtain ⟨rfl,r⟩ := Candidate.read (.inl t) u e
    rw [a.decode s r]

theorem terminal {n : ℤ} (e : rho (foldFree (x*crossGen^m))=rho (foldFree (y*crossGen^n)))
    (d : output x=output y → x=y) : x=y ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  obtain rfl := d t
  rw [map_mul,map_mul,map_mul,map_mul,mul_right_inj] at e
  exact ⟨rfl,Gate.same_power (congrArg value (rho_eq.mpr e))⟩

theorem end_unique {n : ℤ} (a : Modes.Path q i j k x) (b : Modes.Path t r l m y)
    {s : ℤ} (e : rho (foldFree (x*crossGen^s))=rho (foldFree (y*crossGen^n))) :
    x=y ∧ s=n := terminal e ((parsed a).decode (parsed b))

theorem no_cut (h : x*y⁻¹ ≠ 1) (a : Parsed x) (b : Parsed y) :
    rho (foldFree (x*y⁻¹)) ≠ 1 := by
  intro e
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at e
  exact h (mul_inv_eq_one.mpr (a.injective b e))

theorem bridge (a : Modes.Path q j r l x) {s u : ℤ} (b : Modes.Path t s u m y)
    (d : 2≤|i-j|) (h : generator i k*x*y⁻¹≠1) :
    rho (foldFree (generator i k*x*y⁻¹)) ≠ 1 := by
  intro e
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at e
  have z : Tail i x := .inr ⟨_,_,recognized a,d⟩
  exact h (mul_inv_eq_one.mpr (extend (parsed a) z (parsed b) (output_equal e)))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
