import Proofs.CompassGateCuts

/-! The net crossing exponent is strictly cheaper than a path with an internal syllable. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

theorem same_power {i j : ℤ} (e : powerB i=powerB j) : i=j := by
  rw [← (bottom_row i).1,← (bottom_row j).1,bottom,bottom,e]

variable {x : F2} {i j h k l r : ℤ} {P : Prop}

theorem Spelling.net (s : Spelling i x h P) :
    ∃ n : ℤ, V x=powerB n ∧ 2*|n| ≤ h := by
  induction s with
  | start e => exact ⟨_,rfl,le_rfl⟩
  | @prepend i j k h x P _ hj hk ih =>
    obtain ⟨n,t,b⟩ := ih
    refine ⟨j+n,?_,?_⟩
    · rw [V_mul,V_mul,t,axis_value,one_mul,powerB,powerB,zpow_add,V_mul]
    unfold jumpCost
    simp only [abs_eq_max_neg] at b ⊢
    omega

theorem Spelling.shortcut (s : Spelling i x h P) (p : P)
    (hj : j≠0) (hk : k≠0) (b : best i j k) (r u v : ℤ) :
    rho (foldFree (crossGen^j*(axisGen^k*x))) ≠
      rho (foldFree (axisGen^u*crossGen^r*axisGen^v)) := by
  intro a
  obtain ⟨n,t,e⟩ := s.net
  have f := rho_eq.mpr a
  have q : V (crossGen^j*(axisGen^k*x)) = V (axisGen^u*crossGen^r*axisGen^v) :=
    congrArg value f
  rw [V_mul,V_mul,t,axis_value,one_mul,V_mul,V_mul,axis_value,axis_value,one_mul,mul_one,
    powerB,← V_mul,← zpow_add] at q
  have hn := same_power (i:=j+n) (j:=r) q
  have w : breadth (crossGen^j*(axisGen^k*x)) = breadth (axisGen^u*crossGen^r*axisGen^v) :=
    congrArg (fun A : M => width (A 2 2)) f
  rw [breadth_axis,breadth_cross,(s.prepend hj hk).sharp.2.mpr ⟨p,b⟩,jumpCost] at w
  simp only [abs_eq_max_neg] at e w
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
