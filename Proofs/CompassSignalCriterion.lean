import Proofs.CompassSignalFactors

/-! Necessary conditions for every nontrivial kernel braid and a converse witness construction. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

structure Candidate (w : Walk) : Prop where
  nonempty : w ≠ []
  reduced : FreeGroup.IsReduced w
  balanced : heightSum w = 0
  divisible : mask ∣ signal w
  vanishing : energy w = 0
  irregular : ∀ b D, 0 < D → ∀ t, ¬ Follows D b t w

theorem candidate {w : Walk} (hn : w ≠ []) (hr : FreeGroup.IsReduced w) (h : run w = 1) :
    Candidate w :=
  ⟨hn,hr,(closed h).1,mask_identity h,zero_energy h,
    fun _ _ hD _ hf => survives hn hr hD hf h⟩

theorem candidate_braid (w : Walk) (c : Candidate w) (h : run w = 1) :
    braid (FreeGroup.mk w) ≠ 1 ∧ rho (braid (FreeGroup.mk w)) = 1 :=
  decode_walk w c.nonempty c.reduced h

theorem kernel_candidate {x : Braid} (hn : x ≠ 1) (hx : rho x = 1) :
    ∃ w : Walk, Candidate w ∧ run w = 1 ∧ braid (FreeGroup.mk w) = x := by
  obtain ⟨w,hw,h,rfl⟩ := encode_walk hn hx
  exact ⟨w,candidate hw.1 hw.2.1 h,h,rfl⟩

theorem faithful_iff_candidates :
    Function.Injective rho ↔ ∀ w : Walk, Candidate w → run w ≠ 1 := by
  rw [faithful_iff_walks]
  refine ⟨fun h w c he => h w ⟨c.nonempty,c.reduced,closed he⟩ he,
    fun h w hw he => h w (candidate hw.1 hw.2.1 he) he⟩

/-- Matrix equality imposes both divisibility and equality of squared norms. -/
theorem equal_stairs {p q : List ℤ} (h : pathM p = pathM q) :
    factors ∣ poly (stairs p) - poly (stairs q) ∧ normSq (stairs p) = normSq (stairs q) :=
  ⟨stats_iff.mp (stats_equal h),norm_equal h⟩

def stairTest (p : List ℤ) : Prop :=
  ∀ D : ℤ, 0 < D → ∀ t, ¬ Fits D t (stairs p)

theorem free_iff_stairs : Function.Injective Heights.positive ↔
    ∀ p q : List ℤ, 8 ≤ p.length → p.length = q.length →
      stairTest p → stairTest q →
      factors ∣ poly (stairs p) - poly (stairs q) →
      normSq (stairs p) = normSq (stairs q) → pathM p = pathM q → p = q := by
  rw [free_iff_strings]
  refine ⟨fun h _ _ _ _ _ _ _ _ he => h he,fun he p q => ?_⟩
  intro hp
  by_contra hn
  have ha : 8 ≤ p.length := by
    by_contra! h
    exact hn (pathM_seven hp (by omega))
  obtain ⟨a,b⟩ := equal_stairs hp
  exact hn (he p q ha (pathM_length hp)
    (fun _ hd _ hf => hn (pathM_rigid hd hf hp))
    (fun _ hd _ hf => hn (pathM_rigid hd hf hp.symm).symm) a b hp)

end
end Burau4.Compass.Signal
