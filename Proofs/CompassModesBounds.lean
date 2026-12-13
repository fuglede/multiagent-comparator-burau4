import Proofs.CompassModesHeights

/-! Bound the third coordinate relative to each of the first two, even at a cancellation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {q : Modulus} {v : Col} {f g p h k i j a b : ℤ}

theorem plus_c (v : Col) :
    denom*(v.x+v.c)=(T (-2)-T (-1))*Col.flat v + (1-T (-1))*Col.minus v := by
  rw [mul_add,x_formula,c_formula,spread,slope]
  ring

theorem Frame.c_bound (e : Frame v p f a b) :
    Col.Cap (v.x+v.c) (f-1) := by
  apply cap_cancel denom_peak (i:=f-1) _ (by omega)
  rw [plus_c,sub_eq_add_neg,sub_eq_add_neg]
  have r := (peak_T (-1)).neg.after (peak_T (-2)).cap (by decide)
  exact (r.cap.mul e.eq.cap).add (Col.factors.2.2.cap.mul e.low) (by omega) (by omega)

structure Bounds (v : Col) (i j : ℤ) : Prop where
  x : Col.Peak v.x i
  y : Col.Peak v.y j
  xy : i ≤ j+2
  yx : j ≤ i+2
  cx : Col.Cap v.c (i+1)
  cy : Col.Cap v.c (j+1)

theorem regular_bounds (e : Col.Regular v i) : Bounds v i (i-1) :=
  ⟨e.x,e.exact_y,by omega,by omega,e.c.cap.mono (by omega),e.c.cap.mono (by omega)⟩

theorem Frame.bounds (e : Frame v p f a b) (u : Legal q v p f a b) :
    ∃ i j, Bounds v i j := by
  by_cases l : 3≤p-f
  · exact ⟨_,_,regular_bounds (e.reg l)⟩
  obtain ⟨i,x,t,s⟩ := e.x_small u (by omega)
  obtain ⟨c,y,r⟩ := e.y_small u (by omega)
  refine ⟨i,f,x,y.peak (right_ne_zero_of_mul r.ne'),by omega,by omega,?_,?_⟩ <;>
    rw [show v.c= -v.x+(v.x+v.c) by ring] <;>
    exact x.cap.neg.add e.c_bound (by omega) (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
