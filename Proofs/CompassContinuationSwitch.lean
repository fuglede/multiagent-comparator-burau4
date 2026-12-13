import Proofs.CompassContinuationExceptional

/-! A unit switch needs five matching terms. Larger switches require an exceptional sign. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem five_iff (l : height b (p::q::w)=height b (q::w)-1)
    (red : FreeGroup.IsReduced (r::p::q::w)) (n : r.2≠p.2)
    (k : Parity.orient b (disp r p)=1) :
    height b (r::p::q::w)<height b (p::q::w) ↔ depth b p q w 5 := by
  rw [drop_iff,(switch_data red n b).2,k,new_error,l]
  have z := (peak_T 2).neg
  rw [← neg_mul]
  exact ⟨fun a => cap_cancel z a (by omega),fun a => (z.cap.mul a).mono (by omega)⟩

theorem larger (l : height b (p::q::w)=height b (q::w)-1)
    (red : FreeGroup.IsReduced (r::p::q::w)) (n : r.2≠p.2)
    (k : 1<Parity.orient b (disp r p))
    (d : height b (r::p::q::w)<height b (p::q::w)) : oppositeAt b p q w 3 := by
  have t := (Descent.delayed d.le).1
  rw [(switch_data red n b).2] at t
  have x : Col.Cap (leadX b p (q::w)) (height b (q::w)-3) :=
    cap_cancel (peak_T _) t.cap (by omega)
  have g : Col.Cap (T 2*errorAt b p q w + observed b (p::q::w))
      (height b (q::w)-2) := by
    have e : T 2*errorAt b p q w + observed b (p::q::w) =
        -(T 1*leadX b p (q::w)) := by linear_combination new_error b p q w
    rw [e]; exact (x.shift 1).neg.mono (by omega)
  have a := agree_low (switch_positive red n d.le (by omega))
  have z := g.add a.neg (j:=height b (q::w)-2) le_rfl (by omega)
  rw [show ∀ x y z : R, x+y+ -(y-z)=x+z by intros; ring] at z
  have u := z.shift 1
  rw [mul_add,← mul_assoc,← mul_assoc,Col.unit_T,one_mul,← T_add] at u
  exact u.mono (by omega)



theorem switch_iff (l : height b (p::q::w)=height b (q::w)-1)
    (red : FreeGroup.IsReduced (r::p::q::w)) (n : r.2≠p.2)
    (z : ¬oppositeAt b p q w 3) :
    height b (r::p::q::w)<height b (p::q::w) ↔
      Parity.orient b (disp r p)=1 ∧ depth b p q w 5 := by
  constructor
  · intro d
    have k : Parity.orient b (disp r p)=1 := by
      have := (switch_data red n b).1
      by_cases u : Parity.orient b (disp r p)<0
      · have := (switch_negative red n d.le u).height_eq; omega
      have := mt (fun g => larger l red n g d) z
      omega
    exact ⟨k,(five_iff l red n k).mp d⟩
  rintro ⟨k,g⟩
  exact (five_iff l red n k).mpr g
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
