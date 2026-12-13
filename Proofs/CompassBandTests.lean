import Proofs.CompassBandTracking

/-! Combined criteria for signed walks and unique recovery of positive products. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

def admissible (w : Walk) : Prop := Remaining w ∧ ∀ u d, ¬ Tracks d u w

theorem admissible_of_run {w : Walk} (hw : Candidate w) (h : run w = 1) :
    admissible w :=
  ⟨remaining hw h,fun _ _ hf => survives hw.nonempty hw.reduced hf h⟩

theorem kernel_test {x : Braid} (hn : x ≠ 1) (hx : rho x = 1) :
    ∃ w : Walk, admissible w ∧ run w = 1 ∧ braid (FreeGroup.mk w) = x := by
  obtain ⟨w,hw,h,rfl⟩ := kernel_candidate hn hx
  exact ⟨w,admissible_of_run hw h,h,rfl⟩

theorem faithful_iff_tests :
    Function.Injective rho ↔ ∀ w : Walk, admissible w → run w ≠ 1 := by
  rw [faithful_iff_candidates]
  exact ⟨fun h w c => h w c.1.toCandidate,fun h w c he => h w (admissible_of_run c he) he⟩

def Rounded : Scale → List ℤ → Prop
  | _, [] => True
  | u, i::l => 0 < u.den ∧ i = u.round ∧ Rounded u.next l

theorem rounded_iff (u : Scale) (p : List ℤ) :
    Rounded u (stairs p) ↔ Tracks true u (ascent p) := by
  induction p generalizing u with
  | nil => exact Iff.rfl
  | cons i p ih =>
    rw [stairs,Rounded,ih]
    change _ ↔ Tracks true u ((i,true)::ascent p)
    rw [Tracks,show (count (ascent p)).a = p.sum from stats_sum _]
    simp

theorem rounded_eq {p q : List ℤ} {u : Scale} (a : Rounded u p)
    (b : Rounded u q) (hl : p.length = q.length) : p = q := by
  induction p generalizing q u with
  | nil => simpa using hl.symm
  | cons i p ih =>
    cases q with
    | nil => simp at hl
    | cons j q =>
      rw [Rounded] at a b
      rw [a.2.1,b.2.1,ih a.2.2 b.2.2 (by simpa using hl)]

private theorem automatic {p q : List ℤ} {u : Scale} (h : Rounded u (stairs p))
    (hl : p.length = q.length) : Tracks false u (ascent q) := by
  induction p generalizing q u with
  | nil => cases q <;> simp [ascent,Tracks] at hl ⊢
  | cons i p ih =>
    cases q with
    | nil => simp at hl
    | cons j q =>
      rw [stairs,Rounded] at h
      change Tracks false u ((j,true)::ascent q)
      rw [Tracks]
      exact ⟨h.1,by simp,ih h.2.2 (by simpa using hl)⟩

private theorem tracks_zero {u : Scale} {p : List ℤ} (h : Rounded u (stairs p)) :
    excessCost u (ascent p) = 0 := by
  induction p generalizing u with
  | nil => exact excessCost_zero (w := []) rfl _
  | cons i p ih =>
    rw [stairs,Rounded] at h
    change excessCost u ((i,true)::ascent p) = _
    rw [extra_up,ih h.2.2,show (count (ascent p)).a = p.sum from stats_sum _,h.2.1,
      Scale.extra_eq,add_zero]

theorem pathM_rigid {p q : List ℤ} {u : Scale}
    (a : Rounded u (stairs p)) (h : pathM p = pathM q) : p = q := by
  have he := run_ascent.mpr h
  have hz := tracks_zero a
  unfold excessCost bill at hz
  rw [equal_count he,equal_energy he,equal_weighted he,equal_height he] at hz
  have hl := pathM_length h
  have ha := (automatic a hl).both.2 hz
  exact stairs_injective (rounded_eq a ((rounded_iff u q).mpr ha)
    (by rw [length_stairs,length_stairs,hl]))

end
end Burau4.Compass.Signal.Band
