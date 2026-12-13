import Proofs.CompassOffsetsThreshold

/-! At each distinct level, either sign permits an explicit ray of exponents. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v w : List (ℤ × ℤ)} {i j k l : ℤ} {s : EndsAt}

theorem first_iff : passes [(i,k)] ↔ 2≤|k| := by
  rw [passes,Option.isSome_iff_exists,scan]
  simp [accept_iff,valid,beginAt,seed,ready,grow]
  rw [abs_eq_max_neg]
  omega

theorem more_iff (h : scan j l w=some s) (u : i≠j) :
    passes ((i,k)::(j,l)::w) ↔
      required s (Crest.flip l k) (power k (i-j)) ≤ |k| := by
  have t := result h
  have z : power k (i-j)≠0 := by unfold power; split <;> omega
  have g := required_iff (d:=Crest.flip l k) (n:=k.natAbs) t.2 t.1 z
  rw [Int.natCast_natAbs] at g
  constructor
  · intro a
    obtain ⟨_,r⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨b,y,_,_,e,rfl⟩ := cons_iff.mp r
    rw [h] at y
    obtain rfl := Option.some.inj y
    exact g.mp e
  intro b
  have m := required_ge s t.1 (Crest.flip l k) (power k (i-j))
  have nz : k≠0 := by rintro rfl; simp at b m; omega
  exact Option.isSome_iff_exists.mpr ⟨_,cons_iff.mpr ⟨s,h,u,nz,g.mpr b,rfl⟩⟩

theorem extend_both (h : passes ((j,l)::w)) (u : i≠j) :
    ∃ b : ℤ, ∀ k : ℤ, b≤|k| → passes ((i,k)::(j,l)::w) := by
  obtain ⟨s,t⟩ := Option.isSome_iff_exists.mp h
  refine ⟨max (required s (Crest.flip l (-1)) (-(i-j)))
    (required s (Crest.flip l 1) (i-j)),?_⟩
  intro k a
  rw [more_iff t u]
  by_cases z : k<0
  · simpa [Crest.flip,z,power] using (le_max_left _ _).trans a
  simpa [Crest.flip,z,power] using (le_max_right _ _).trans a

theorem distant_iff (h : passes ((j,l)::w)) (u : 3≤|i-j|) :
    passes ((i,k)::(j,l)::w) ↔ 3≤|k| := by
  obtain ⟨s,t⟩ := Option.isSome_iff_exists.mp h
  rw [more_iff t (by rintro rfl; simp at u),required,abs_power,threshold]
  split_ifs <;> first | rfl | omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
