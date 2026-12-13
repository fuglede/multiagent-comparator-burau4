import Proofs.CompassParityJumps

/-! A restriction on adjacent differences suffices, independently for each of the two words. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

variable {p q : List ℤ} {s : Bool} {d : ℤ}

theorem Jump.satisfies {P : ℤ → Prop} (j : Jump p s d)
    (a : p.IsChain (fun i k => P (k-i))) : P d := by
  induction p generalizing s with
  | nil => exact False.elim j
  | cons i p ih =>
    cases p with
    | nil => exact False.elim j
    | cons k p =>
      obtain ⟨h,t⟩ := List.isChain_cons_cons.mp a
      rcases j with ⟨_,rfl⟩|u
      · exact h
      exact ih u t

theorem apart_of_chain {P : ℤ → Prop} (a : p.IsChain (fun i k => P (k-i)))
    (f : ∀ i j, P i → P j → |i+j|≠1) : Apart p :=
  fun _ _ u v => f _ _ (u.satisfies a) (v.satisfies a)

theorem monotone (a : p.IsChain (· < ·) ∨ p.IsChain (· > ·)) : Apart p := by
  rcases a with a|a
  · have h : p.IsChain (fun i k => 0 < k-i) := by simpa using a
    apply apart_of_chain (P:=fun k => 0<k) h
    intro i j r u; rw [abs_eq_max_neg]; omega
  have h : p.IsChain (fun i k => k-i < 0) := by simpa using a
  apply apart_of_chain (P:=fun k => k<0) h
  intro i j r u; rw [abs_eq_max_neg]; omega

theorem same_residue {m : ℤ} (hm : 2≤m)
    (a : p.IsChain (fun i k => m ∣ k-i)) : Apart p := by
  apply apart_of_chain (P:=fun k => m ∣ k) a
  intro i j r u t
  have g : m ∣ |i+j| := by
    rcases abs_choice (i+j) with h|h <;> rw [h]
    · exact dvd_add r u
    exact dvd_neg.mpr (dvd_add r u)
  rw [t] at g
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) g
  omega

theorem same_parity {t : ℤ} (a : p.IsChain (fun i k => 2 ∣ k-i-t)) : Apart p := by
  apply apart_of_chain (P:=fun k => 2 ∣ k-t) a
  intro i j r u; rw [abs_eq_max_neg]; omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
