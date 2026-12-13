import Proofs.CompassExcessResolve

/-! Powers have persistent ambiguity from the third letter on and a unique strictly climbing explanation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Excess
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {n : ℕ}

theorem power_climbs (b : Bool) (q : Parity.Letter) (n : ℕ) :
    succeeds b (powerTail q n)=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power_succ]
    exact extend_rise ih (power_rise _ _ _)

theorem power_zero (b : Bool) (q : Parity.Letter) (n : ℕ) :
    excess b q.2 (powerTail q n)=0 := by
  induction n with
  | zero => simp [excess,gain,powerTail,charge_nil,Parity.orient]
  | succ n ih =>
    rw [power_succ,step_exact,ih,ite_eq_left rfl,← power_succ,power_height,power_height]; omega

theorem power_clear (b : Bool) (q : Parity.Letter) (n : ℕ) : clear b (powerTail q n) :=
  cheap.clear ⟨q.2,by rw [power_zero]; decide⟩ (power_climbs _ _ _)

theorem power_ambiguity (h : 2≤n) (q : Parity.Letter) (b : Bool) :
    saved b q (powerTail q n)=some (topPair b (q::powerTail q n)) := by
  have t := power_climbs b q (n+1)
  rw [power_succ] at t
  obtain ⟨r,s,e⟩ := shift_exists b q 1
  exact (repeated_iff t).mpr ⟨r,s,(power_fall s).mpr ⟨e,h⟩⟩

theorem power_fails (h : 3≤n) (q : Parity.Letter) (b : Bool) :
    Leading.passes b (powerTail q n)=false := by
  cases n with
  | zero => omega
  | succ n =>
    rw [power_succ]
    exact Bool.eq_false_iff.mpr fun f =>
      (passes_iff.mp f).2 [] q _ rfl (power_ambiguity (by omega) q b)

theorem power_unique (a : succeeds b w=true)
    (e : output (Y (powerTail q n))=output (Y w)) : powerTail q n=w :=
  (power_clear b q n).unique a e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Excess
