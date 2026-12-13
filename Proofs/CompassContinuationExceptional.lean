import Proofs.CompassContinuationStraight

/-! A deeper first fall or an unusually large switch requires an opposite leading coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

def oppositeAt (b : Bool) (p q : Parity.Letter) (w : Walk) (n : ℤ) :=
  Col.Cap (T n*errorAt b p q w + observed b (q::w)) (height b (q::w)-1)

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem first_relation (b : Bool) (p q : Parity.Letter) (w : Walk) :
    T 1*observed b (p::q::w) =
      (T 2*errorAt b p q w + observed b (q::w)) + T 1*errorAt b p q w := by
  rw [refresh_c,mul_add,← mul_assoc (T 1) (T (-1)),
      Col.unit_T,one_mul]
  have r : T (2:ℤ)=(T 1:R)*T 1 := by rw [← T_add]; rfl
  simp only [C',neg_zero,T_zero,mul_one,r,errorAt]
  ring

theorem deep_iff (d : height b (p::q::w)<height b (q::w)) :
    height b (p::q::w)<height b (q::w)-1 ↔ oppositeAt b p q w 2 := by
  have t := (measured b (p::q::w)).shift 1
  rw [first_relation] at t
  have j := (drop_iff.mp d).shift 1
  constructor
  · intro l
    have r := t.cap.add j.neg (j:=height b (q::w)-1) (by omega) (by omega)
    rw [errorAt,add_neg_cancel_right] at r
    exact r
  intro l
  have := t.le (l.add j (j:=height b (q::w)-1) le_rfl (by omega))
  omega

theorem no_opposite {n : ℤ} {j : ℤ} (c : PosAt (observed b (q::w)) (height b (q::w)))
    (f : PosAt (errorAt b p q w) j) : ¬oppositeAt b p q w n := by
  intro l
  have := ((f.shift n).add c).peak.le l
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
