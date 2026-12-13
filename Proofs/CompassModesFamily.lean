import Proofs.CompassModesPath

/-! Collect powers in any family with isolated pairs two levels apart. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {α : Type} {M : α → Modulus} {r u : α → ℤ}

structure Clusters (M : α → Modulus) (r u : α → ℤ) : Prop where
  step (i j : α) : i≠j → |r i-r j|=2 ∨ 3≤|r i-r j|
  same (i j : α) : |r i-r j|=2 → M i=M j
  turn (i j k : α) : |r i-r j|=2 → |r j-r k|=2 → r i=r k
  nz (i : α) : u i≠0
  dvd (i : α) : (M i).val ∣ u i

theorem Clusters.collect (p : Clusters M r u) (w : List (α × Bool)) (d : α) (s : Bool)
    (h : FreeGroup.IsReduced ((d,s)::w)) :
    ∃ (n : ℕ) (j : α), Path (M d) (r d) (r j) (((n:ℤ)+1)*signedPower u d s)
      (familyMap r u (FreeGroup.mk ((d,s)::w))) := by
  have he (d : α) (s : Bool) : signedPower u d s≠0 := by
    unfold signedPower; split <;> simp [p.nz]
  have hm (d : α) (s : Bool) : (M d).val ∣ signedPower u d s := by
    unfold signedPower; split <;> simp [p.dvd]
  induction w generalizing d s with
  | nil =>
    refine ⟨0,d,?_⟩
    rw [family_cons,show FreeGroup.mk ([] : List (α × Bool)) = 1 from rfl,map_one,mul_one]
    simpa using Path.start (r d) (he d s) (hm d s)
  | cons q w ih =>
    obtain ⟨e,b⟩ := q
    obtain ⟨t,h'⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨n,j,f⟩ := ih e b h'
    rw [family_cons]
    by_cases de : d=e
    · have sb : s=b := t de
      subst e b
      refine ⟨n+1,j,?_⟩
      have z : (↑(n+1:ℕ)+1 : ℤ)*signedPower u d s =
        signedPower u d s + (↑n+1)*signedPower u d s := by push_cast; ring
      rw [z]
      apply f.add_power
      · rw [← z]; exact mul_ne_zero (by omega) (he d s)
      rw [← z]; exact dvd_mul_of_dvd_right (hm _ _) _
    refine ⟨0,e,?_⟩
    rw [Nat.cast_zero,zero_add,one_mul]
    exact f.more (p.step _ _ de) (p.same _ _) (p.turn _ _ _) (he _ _) (hm _ _)

theorem Clusters.off_axis (p : Clusters M r u) {w : FreeGroup α} (hw : w≠1) (t : ℤ) :
    rho (foldFree (familyMap r u w)) ≠ rho (foldFree (crossGen^t)) := by
  classical
  have hr := FreeGroup.isReduced_toWord (x := w)
  rw [← FreeGroup.mk_toWord (x := w)]
  cases h : w.toWord with
  | nil => exact (hw (FreeGroup.toWord_eq_nil_iff.mp h)).elim
  | cons q tail =>
    rw [h] at hr
    obtain ⟨d,s⟩ := q
    obtain ⟨_,_,a⟩ := p.collect tail d s hr
    exact a.off_axis t

theorem Clusters.injective (p : Clusters M r u) :
    Function.Injective ((rho.comp foldFree).comp (familyMap r u)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro w hw
  change rho (foldFree (familyMap r u w)) = 1 at hw
  change w = 1
  by_contra hn
  exact p.off_axis hn 0 (by simpa using hw)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
