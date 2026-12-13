import Proofs.CompassOffsetsFar

/-! The exceptional shift has one zero in its transition matrix. The opposite shift swaps its output. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v w : Col} {p f m i j k l : ℤ} {d : Bool} {n : ℕ} {a : Profile}

theorem switch_rise (e : Resolve.Gap v p f) :
    Col.Peak (Col.plus (change (-2) v)) (f+2) := by
  rw [plus_change]
  have z := (peak_T 1).after peak_one.cap (by decide)
  have r := (z.mul weight_peak).mul e.flat
  rw [show (1:ℤ)+1+f=f+2 by omega] at r
  exact r.add ((scalar_peak.cap.shift 1).neg.mul e.low) (by omega)

theorem switch_flat (e : Resolve.Gap v p f) :
    EvenAt (change (-2) v) p := by
  have t := e.reg
  have x := t.exact_y.shift 2
  rw [show 2+(p-1-1)=p by omega] at x
  have y := t.x.cap.shift (-2)
  constructor
  · simp only [Col.flat,change,neg_neg]
    exact (x.add y (by omega)).add (slope_mark.cap.mul t.c.cap) (by omega)
  simp only [Col.minus,change,neg_neg]
  exact (x.add (y.shift (-1)) (by omega)).add ((long_mark.cap.shift (-1)).mul t.c.cap)
    (by omega)

theorem records.two_left (h : records a v) (t : ready a) :
    records ⟨2-a.rise,0⟩ (pivot true (-2) v) := by
  obtain ⟨p,f,m,u,e,r,s⟩ := h.data t
  exact certify (switch_rise u) (switch_flat u).flat (switch_flat u).low (by omega) (by omega)

theorem records.two_right (h : records a v) (t : ready a) :
    records ⟨1,a.rise-1⟩ (pivot false 2 v) := by
  obtain ⟨p,f,m,u,e,r,s⟩ := h.data t
  have z : pivot false 2 v = (change (-2) v).swap := by
    simp [pivot,change,Col.swap]
  rw [z]
  apply certify (p:=1+p) (f:=p) (m:=-1+(f+2)) _ _ _ (by omega) (by omega)
  · rw [plus_swap]; exact (switch_flat u).low.shift 1
  · rw [flat_swap]; exact (switch_flat u).flat
  rw [minus_swap]; exact (switch_rise u).shift (-1)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
