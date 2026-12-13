import Proofs.CompassModesSwitch

/-! On the exceptional switch, the two nonvanishing conditions exchange roles. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {f g p h k i j a b : ℤ}

theorem transport {A F X Y : R} (s : Strong (A+F) (f-2))
    (t : Strong (A-spread*F) (f-2))
    (r : Col.Cap (X-slope*spread*F) (f-3))
    (q : Col.Cap (Y+slope*A) (f-3)) :
    Strong (X+Y) (f-2) ∧ Strong (X-spread*Y) (f-2) := by
  constructor
  · apply (t.neg.mul (slope_mark.peak (by decide))).err (j:=f-3) _ (by omega)
    rw [show X+Y-slope* -(A-spread*F)=(X-slope*spread*F)+(Y+slope*A) by ring]
    exact r.add q le_rfl le_rfl
  apply (s.mul (uv.peak (by decide))).err (j:=f-3) _ (by omega)
  rw [show X-spread*Y-slope*spread*(A+F)=
    (X-slope*spread*F)+ -(spread*(Y+slope*A)) by ring]
  exact r.add (spread_mark.cap.mul q).neg le_rfl (by omega)

theorem Frame.sep_run (e : Frame v p f a b) (l : 5 ≤ p-f) (s : Sep v p f) (n : ℕ) :
    Sep (Col.run n (Col.change (-2) v)) ((n:ℤ)+(f+2)) p := by
  obtain ⟨r,q⟩ := transport s.1 s.2 e.plus_err (e.flat_err l)
  have z : T (f-p)*(T (p-(↑n+(f+2)))*Col.plus (Col.run n (Col.change (-2) v))) =
      T (-2)*Col.plus (Col.change (-2) v) := by
    rw [plus_run,← mul_assoc,← T_add,← mul_assoc,← T_add]
    congr 2
    omega
  unfold Sep
  rw [flat_run]
  rw [← z] at r q
  constructor
  · rw [← mul_add] at r
    exact r.cancel (peak_T _) (by omega)
  rw [mul_left_comm spread,← mul_sub] at q
  exact q.cancel (peak_T _) (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
