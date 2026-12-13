import Proofs.CompassOffsetsUnit

/-! The profile forgets all earlier degrees when the shift dominates by two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v w : Col} {p f m i j k l : ℤ} {d : Bool} {n : ℕ} {a : Profile}

theorem left (u : Col.Peak v.x i) (e : Col.Cap v.y (i-2)) (b : Col.Cap v.c (i-2)) :
    records ⟨0,0⟩ v := by
  apply certify (p:=i) (f:=i) (m:=i) _ _ _ (by omega) (by omega)
  · exact (u.add (e.shift 1) (by omega)).add (long_mark.cap.mul b) (by omega)
  · exact (u.add e (by omega)).add (slope_mark.cap.mul b) (by omega)
  exact (u.add (e.shift (-1)) (by omega)).add ((long_mark.cap.shift (-1)).mul b) (by omega)

theorem right (u : Col.Peak v.y i) (e : Col.Cap v.x (i-2)) (b : Col.Cap v.c (i-2)) :
    records ⟨1,1⟩ v := by
  apply certify (p:=1+i) (f:=i) (m:=-1+i) _ _ _ (by omega) (by omega)
  · exact ((u.shift 1).after e (by omega)).add (long_mark.cap.mul b) (by omega)
  · exact (u.after e (by omega)).add (slope_mark.cap.mul b) (by omega)
  exact ((u.shift (-1)).after e (by omega)).add ((long_mark.cap.shift (-1)).mul b) (by omega)

theorem records.leftward (h : records a v) (t : ready a) (l : k≤ -2)
    (s : d=true → k≤ -3) : records ⟨0,0⟩ (pivot d k v) := by
  obtain ⟨i,u⟩ := h.strong t
  obtain ⟨f,e⟩ := u
  have r := e.reg
  cases d
  · apply left (i:=-k+(i-1))
    · exact r.x.shift _
    · exact (r.y.shift k).mono (by omega)
    exact r.c.cap.mono (by omega)
  specialize s rfl
  apply left (i:=-k+(i-1-1))
  · exact r.exact_y.shift _
  · exact (r.x.cap.shift k).mono (by omega)
  exact r.c.cap.mono (by omega)

theorem records.rightward (h : records a v) (t : ready a) (l : 2≤k)
    (s : d=false → 3≤k) : records ⟨1,1⟩ (pivot d k v) := by
  obtain ⟨i,f,e⟩ := h.strong t
  have r := e.reg
  cases d
  · specialize s rfl
    apply right (i:=k+(i-1-1))
    · exact r.exact_y.shift _
    · exact (r.x.cap.shift (-k)).mono (by omega)
    exact r.c.cap.mono (by omega)
  apply right (i:=k+(i-1))
  · exact r.x.shift _
  · exact (r.y.shift (-k)).mono (by omega)
  exact r.c.cap.mono (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
