import Proofs.CompassParityRecover

/-! A collision needs both signs of the unit sum. Weakly monotone paths in one direction are rigid. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

variable {p q : List ℤ} {t : ℤ}

theorem Avoid.unique (s : t=1 ∨ t= -1) (a : Avoid t p) (b : Avoid t q)
    (e : pathM p=pathM q) : p=q := by
  rcases s with rfl|rfl
  · exact a.top.unique b.top e
  exact a.bottom.unique b.bottom e

theorem both_units (e : pathM p=pathM q) (n : p≠q) (t : ℤ) (s : t=1 ∨ t= -1) :
    ∃ r ∈ [p,q], ∃ d f, Jump r false d ∧ Jump r true f ∧ d+f=t := by
  by_contra! h
  exact n (Avoid.unique s (fun _ _ => h p (by simp) _ _) (fun _ _ => h q (by simp) _ _) e)

theorem avoid_of_chain {P : ℤ → Prop} (a : p.IsChain (fun i j => P (j-i)))
    (f : ∀ i j, P i → P j → i+j≠t) : Avoid t p :=
  fun _ _ u v => f _ _ (u.satisfies a) (v.satisfies a)

theorem rising (a : p.IsChain (· ≤ ·)) : Avoid (-1) p := by
  apply avoid_of_chain (P:=fun k => 0≤k) (by simpa using a)
  intro i j r u; omega

theorem falling (a : p.IsChain (· ≥ ·)) : Avoid 1 p := by
  apply avoid_of_chain (P:=fun k => k≤0) (by simpa using a)
  intro i j r u; omega

theorem sorted_unique (a : p.IsChain (· ≤ ·)) (c : q.IsChain (· ≤ ·))
    (e : pathM p=pathM q) : p=q := (rising a).bottom.unique (rising c).bottom e

theorem positive_one_end {v w : List Bool}
    (a : ClearAt b (indices 0 v)) (c : ClearAt b (indices 0 w))
    (e : Heights.positive v=Heights.positive w) : v=w := by
  obtain ⟨f,r⟩ := signature.mp (product_eq e)
  have g := recover_indices v 0
  rw [a.unique c f,r,recover_indices] at g
  exact g.symm

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
