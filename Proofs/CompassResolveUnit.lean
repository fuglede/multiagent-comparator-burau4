import Proofs.CompassResolveQuiet

/-! At the remaining adjacent switch the two eigenforms acquire exactly the same degree. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

variable {v w : Col} {q : Modulus} {p f a b i j h k l : ℤ} {d : Bool}

theorem flat_unit (v : Col) : Col.flat (Col.change (-1) v) =
    P*Col.flat v - (T 1+1)*Col.minus v := by
  simp only [Col.flat,change,neg_neg,P,Sides.S,Col.minus]
  linear_combination (v.y+(T 1+T (-1))*v.c)*Col.unit_T

theorem minus_unit (v : Col) : Col.minus (Col.change (-1) v) =
    (P+T (-2))*Col.flat v-P*Col.minus v := by
  simp only [Col.flat,change,neg_neg,P,Sides.S,Col.minus,Modes.powers]
  linear_combination (v.y+(T 1+2*T (-1)+1)*v.c)*Col.unit_T

theorem Quiet.excludes {g : ℤ} (e : Quiet v) (a : Col.Cap (Col.flat v) g)
    (b : Col.Peak (Col.minus v) g) : False := by
  obtain ⟨_,u,t⟩ := e
  have := u.le a
  have := b.le t
  omega

theorem Quiet.switch (e : Quiet v) : ¬Quiet (pivot true (-1) v) := by
  obtain ⟨f,u,t⟩ := e
  intro eq
  apply eq.excludes (g:=1+f)
  · change Col.Cap (Col.flat (change (-1) v)) _
    rw [flat_unit,sub_eq_add_neg]
    have z := (peak_T 1).add peak_one.cap (by decide)
    exact (scalar_peak.cap.mul u.cap).add (z.cap.mul t).neg le_rfl (by omega)
  change Col.Peak (Col.minus (change (-1) v)) _
  rw [minus_unit,sub_eq_add_neg]
  have z := scalar_peak.add (peak_T (-2)).cap (by decide)
  exact (z.mul u).add (scalar_peak.cap.mul t).neg (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
