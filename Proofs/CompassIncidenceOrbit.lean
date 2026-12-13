import Proofs.CompassIncidencePair

/-! The orbit of the scalar line can be recognized using turns and a single reflection. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


inductive Reach : Coord → Prop
  | start {p : Coord} (h : onLine p) : Reach p
  | move {p : Coord} (i : ℤ) (h : Reach p) : Reach (turn i p)
  | flip {p : Coord} (h : Reach p) : Reach (mirror p)

theorem reach_turn (i : ℤ) (p : Coord) : Reach (turn i p) ↔ Reach p := by
  refine ⟨fun h => ?_,.move i⟩
  simpa only [turn_left] using h.move (-i)

theorem reach_mirror (p : Coord) : Reach (mirror p) ↔ Reach p := by
  exact ⟨fun h => by simpa only [mirror_twice] using h.flip,.flip⟩

theorem reach_prefix {u : F2} (h : u ∈ H) (x : F2) :
    Reach (vec (u*x)) ↔ Reach (vec x) := by
  obtain ⟨l,rfl⟩ := represent h
  clear h
  induction l with
  | nil => rw [prod_nil,one_mul]
  | cons p l ih =>
    obtain ⟨d,i⟩ := p
    rw [prod_cons,mul_assoc]
    cases d
    · rw [turn_axis,reach_turn,ih]
    · rw [turn_other,reach_mirror,reach_turn,reach_mirror,ih]

def attainable (x : F2) := ∃ u ∈ H, hit (u*x)

private theorem before {x u : F2} (hu : u ∈ H) (h : attainable (u*x)) :
    attainable x := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v*u,H.mul_mem hv hu,by rwa [mul_assoc]⟩

theorem Reach.lift {p : Coord} (hp : Reach p) (x : F2) (e : vec x = p ∨ mirror (vec x) = p) :
    attainable x := by
  induction hp generalizing x with
  | @start p h =>
    rcases e with rfl|rfl
    · exact ⟨1,H.one_mem,by rw [one_mul]; exact h⟩
    · exact ⟨_,H.zpow_mem (color_mem false) 1,by
        change onLine (vec (color false ^ (1:ℤ)*x))
        rw [turn_axis]; exact on_mirror h⟩
  | @move p i _ ih =>
    rcases e with e|e
    · apply before (H.zpow_mem (color_mem false) (-i))
      exact ih _ (.inl (by rw [turn_axis,e,turn_left]))
    · apply before (H.zpow_mem (color_mem true) (-i))
      exact ih _ (.inr (by rw [turn_other,mirror_twice,e,turn_left]))
  | @flip p _ ih =>
    rcases e with e|e
    · exact ih x (.inr (by rw [e,mirror_twice]))
    · exact ih x (.inl (by rw [← mirror_twice (vec x),e,mirror_twice]))

theorem reach_iff (x : F2) : Reach (vec x) ↔ attainable x := by
  refine ⟨fun h => h.lift x (.inl rfl),?_⟩
  rintro ⟨u,hu,h⟩
  exact (reach_prefix hu x).mp (.start h)

theorem orbit_witness {x : F2} (h : Reach (vec x)) (hx : x ∉ H) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  obtain ⟨u,hu,e⟩ := (reach_iff x).mp h
  exact ⟨_,certificate e (fun he => hx (by simpa using H.mul_mem (H.inv_mem hu) he))⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
