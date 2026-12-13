import Proofs.CompassModesPeriod

/-! Free triples with common divisor at least four and period at least five. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {m : ℤ}

theorem separated_pairs (q : Modulus) (hm : 5≤m) (u : Bool → ℤ)
    (hu : ∀ i, u i≠0) (du : ∀ i, q.val ∣ u i) :
    Clusters (fun _ => q) (fun d : ℤ × Bool => m*d.1 + (if d.2 then 2 else 0)) (fun d => u d.2) := by
  have far (i j : ℤ) (e : i≠j) : 5≤|m*i-m*j| := by
    rw [← mul_sub,abs_mul,abs_of_pos (by omega : 0 < m)]
    have t : 1≤|i-j| := by rw [abs_eq_max_neg]; omega
    exact hm.trans (le_mul_of_one_le_right (by omega) t)
  have apart (i j : ℤ) (a b : Bool) (e : i≠j) :
      3≤|m*i+(if a then 2 else 0)-(m*j+(if b then 2 else 0))| := by
    have h := far i j e
    rw [abs_eq_max_neg] at h ⊢
    split_ifs <;> omega
  have close (i j : ℤ) (a b : Bool)
      (e : |m*i+(if a then 2 else 0)-(m*j+(if b then 2 else 0))|=2) : i=j ∧ a≠b := by
    constructor
    · by_contra z
      have := apart i j a b z
      omega
    rintro rfl
    by_cases z : i=j
    · simp [z] at e
    have := apart i j a a z
    omega
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases e : i=j
    · subst j
      left
      cases a <;> cases b <;> simp [abs_eq_max_neg] at h ⊢
    exact .inr (apart i j a b e)
  · exact fun _ _ _ => rfl
  · rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ x y
    obtain ⟨rfl,z⟩ := close i j a b x
    obtain ⟨rfl,w⟩ := close i k b c y
    have ac : a=c := by cases a <;> cases b <;> cases c <;> simp at z w ⊢
    rw [ac]
  · exact fun d => hu d.2
  exact fun d => du d.2

theorem triple (q : Modulus) (hm : 5≤m) (u : Bool → ℤ) (hu : ∀ i, u i≠0) (du : ∀ i, q.val ∣ u i) :
    Function.Injective ((rho.comp foldFree).comp (FreeGroup.lift fun d : Option Bool =>
      d.elim (crossGen^m) (fun i : Bool => generator (if i then 2 else 0) (u i)))) :=
  periodic_injective (m:=m) (r:=fun i : Bool => if i then 2 else 0) (u:=u)
    (by omega : m ≠ 0) (separated_pairs q hm u hu du)

theorem free_three_for (hm : 5≤m) :
    Function.Injective ((rho.comp foldFree).comp (FreeGroup.lift fun d : Option Bool =>
      match d with
      | none => crossGen^m
      | some false => axisGen^4
      | some true => crossGen^(-2:ℤ)*axisGen^4*crossGen^2)) := by
  let f : Option Bool → F2 := fun d =>
    match d with
    | none => crossGen^m
    | some false => axisGen^4
    | some true => crossGen^(-2:ℤ)*axisGen^4*crossGen^2
  have e : f = (fun d : Option Bool =>
      d.elim (crossGen^m) (fun i : Bool => generator (if i then 2 else 0) 4)) := by
    funext d
    rcases d with _|(_|_) <;> simp [f,generator]
  change Function.Injective ((rho.comp foldFree).comp (FreeGroup.lift f))
  rw [e]
  exact triple four hm (fun _ => 4) (by decide) (by decide)

theorem free_three :
    Function.Injective ((rho.comp foldFree).comp (FreeGroup.lift fun d : Option Bool =>
      match d with
      | none => crossGen^6
      | some false => axisGen^4
      | some true => crossGen^(-2:ℤ)*axisGen^4*crossGen^2)) := by
  simpa using free_three_for (m:=6) (by decide)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
