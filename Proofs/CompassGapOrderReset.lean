import Proofs.CompassGapOrderTurn

/-! Unequal opposite leading coefficients give the ordering at once, regardless of earlier steps. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

variable {v : Col} {h i a m : ℤ} {t : Leading.Track}

theorem first_gap (d : Double v h a m) (n : a≠0)
    (u : v.y=0 ∨ ∃ i b, Mark v.y i b ∧ b≠0 ∧ b+a≠0) : Gap v := by
  have g : Jet (v.x+v.c) h 0 0 := by
    simpa only [neg_add_cancel] using d.x.add d.c
  have e : Jet (v.x+v.c) (h-1) 0 _ := ⟨g.drop,rfl⟩
  apply sufficient (i:=h-1) (e.drop.cap.mono (by omega))
  intro k y
  have z := d.c.mark.peak n
  rcases u with f|⟨j,b,f,l,r⟩
  · rw [f,mul_zero,zero_add] at y
    have := z.le y; omega
  have w := f.shift k
  rcases lt_trichotomy (k+j) h with t|t|t
  · have := (z.after w.cap t).le y; omega
  · rw [t] at w
    have := ((w.add d.c.mark).peak r).le y; omega
  have := ((w.peak l).add z.cap t).le y; omega

theorem reset (x : t.valid v) (u : t.c.a≠ -t.y.a) : Gap v := by
  apply first_gap x.1 x.2.1
  have f := x.2.2
  rw [Leading.Two.reads] at f
  split at f
  · exact .inl f
  next l => exact .inr ⟨_,_,f.mark,l,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
