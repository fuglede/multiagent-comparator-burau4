import Proofs.CompassOffsetsProfile

/-! Exact degree differences at a level change by one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v w : Col} {p f m i j k l : ℤ} {d : Bool} {n : ℕ} {a : Profile}

def upOne (d : Bool) (a : Profile) : Profile :=
  ⟨1, if d then a.rise+a.fall else 2-a.rise⟩

def downOne (d : Bool) (a : Profile) : Profile :=
  ⟨if d then a.rise-1 else 1-a.rise-a.fall,0⟩

theorem records.up_one (h : records a v) (t : ready a) (d : Bool) :
    records (upOne d a) (pivot d 1 v) := by
  obtain ⟨p,f,m,u,e,r,s⟩ := h.data t
  cases d
  · have z : Col.Peak (Col.minus (pivot false 1 v)) (-1+p) := by
      change Col.Peak (Col.minus (change (-1) v).swap) _
      rw [minus_swap,plus_fixed]; exact u.up.shift _
    exact certify u.right.up u.right.flat z (by omega)
      (show 2-a.rise=1+f-(-1+p) by omega)
  have z : Col.Peak (Col.minus (change 1 v)) m := by rwa [minus_fixed]
  exact certify u.plus.up u.plus.flat z (by omega) (show a.rise+a.fall=p-m by omega)

theorem records.down_one (h : records a v) (t : ready a) (d : Bool) :
    records (downOne d a) (pivot d (-1) v) := by
  obtain ⟨p,f,m,u,e,r,s⟩ := h.data t
  cases d
  · have z : Col.Peak (Col.plus (pivot false (-1) v)) (1+m) := by
      change Col.Peak (Col.plus (change 1 v).swap) _
      rw [plus_swap,minus_fixed]; exact e.shift _
    exact certify z u.left.flat u.left.low (show 1-a.rise-a.fall=1+m-p by omega) (by omega)
  have z : Col.Peak (Col.plus (change (-1) v)) p := by rw [plus_fixed]; exact u.up
  exact certify z u.minus.flat u.minus.low (show a.rise-1=p-(1+f) by omega) (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
