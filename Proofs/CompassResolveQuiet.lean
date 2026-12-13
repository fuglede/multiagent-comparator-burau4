import Proofs.CompassModesTriple

/-! A test for an arbitrary nonzero leading power in front of a bounded column. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

variable {v w : Col} {q : Modulus} {p f a b i j h k l : ℤ} {d : Bool}

def Quiet (v : Col) : Prop := ∃ f, Col.Peak (Col.flat v) f ∧ Col.Cap (Col.minus v) (f-1)

theorem from_frame (e : Frame v p f a b) : Quiet v :=
  ⟨_,e.eq.peak e.eb,e.low.mono (by omega)⟩

theorem from_relay (e : Relay q k v) : Quiet v := by
  rcases e.1 with h|⟨_,_,_,_,r,_⟩
  · rcases e.2 with z|⟨_,_,_,_,r,_⟩
    · omega
    exact from_frame r
  exact from_frame r

theorem after_power {n : ℕ} (a : Col.Peak (Col.flat v) f)
    (b : Col.Cap (Col.minus v) f) (hn : 0 < n) : Quiet (Col.run n v) := by
  refine ⟨f,by rwa [flat_run],?_⟩
  rw [minus_run]
  exact (b.shift (-(n:ℤ))).mono (by omega)

theorem after_left {n : ℕ} (a : Col.Peak v.x i) (b : Col.Cap v.y (i-1))
    (c : Col.Cap v.c (i-1)) (hn : 0 < n) : Quiet (Col.run n v) := by
  apply after_power (f:=i) _ _ hn
  · exact (a.add b (by omega)).add (slope_mark.cap.mul c) (by omega)
  exact minus_bound a.cap (b.mono (by omega)) (c.mono (by omega))

theorem after_right {n : ℕ} (a : Col.Peak v.y i) (b : Col.Cap v.x (i-1))
    (c : Col.Cap v.c (i-1)) (hn : 0 < n) : Quiet (Col.run n v) := by
  apply after_power (f:=i) _ _ hn
  · exact (a.after b (by omega)).add (slope_mark.cap.mul c) (by omega)
  exact minus_bound (b.mono (by omega)) (a.cap.mono (by omega)) (c.mono (by omega))

theorem after_jump {n : ℕ} (e : Bounds v i j) (h : 2≤|k|) (d : Bool) (hn : 0 < n) :
    Quiet (Col.run n (pivot d k v)) := by
  have a := e.xy
  have b := e.yx
  rw [abs_eq_max_neg] at h
  by_cases z : k<0
  · cases d
    · apply after_left (i:= -k+i) _ _ _ hn
      · exact e.x.shift _
      · exact (e.y.cap.shift k).mono (by omega)
      exact e.cx.mono (by omega)
    apply after_left (i:= -k+j) _ _ _ hn
    · exact e.y.shift _
    · exact (e.x.cap.shift k).mono (by omega)
    exact e.cy.mono (by omega)
  cases d
  · apply after_right (i:=k+j) _ _ _ hn
    · exact e.y.shift _
    · exact (e.x.cap.shift (-k)).mono (by omega)
    exact e.cy.mono (by omega)
  apply after_right (i:=k+i) _ _ _ hn
  · exact e.x.shift _
  · exact (e.y.cap.shift (-k)).mono (by omega)
  exact e.cx.mono (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
