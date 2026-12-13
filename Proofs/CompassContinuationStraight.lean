import Proofs.CompassContinuationErrors

/-! A second strict fall without a sign change needs exactly the first four terms to match or more. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem four_iff (a : height b w<height b (q::w)) :
    Col.Cap (T (-1)*leadX b q w + observed b (p::q::w)) (height b (q::w)-3) ↔
      depth b p q w 4 := by
  rw [old_error]
  have z := (active_old a).shift (-1)
  have f : Col.Peak (C' 0) 1 := ends_reflection.2.2.1.hi
  constructor
  · intro l
    have g := l.add z.neg (j:=height b (q::w)-3) le_rfl (by omega)
    rw [add_comm _ (C' 0 * _),add_neg_cancel_right] at g
    exact cap_cancel f g (by omega)
  intro l
  exact z.add (f.cap.mul l) (by omega) (by omega)

theorem straight_iff (a : height b w<height b (q::w))
    (l : height b (p::q::w)=height b (q::w)-1) (s : r.2=p.2) (t : p.2=q.2) :
    height b (r::p::q::w)<height b (p::q::w) ↔
      Parity.orient b (bend r p q)= -1 ∧ depth b p q w 4 := by
  have e (h : Parity.orient b (bend r p q)= -1) :
      height b (r::p::q::w)<height b (p::q::w) ↔ depth b p q w 4 := by
    rw [drop_iff,copied s t,h,l,show ∀ x : ℤ, x-1-2=x-3 by intros; omega]
    exact four_iff a
  constructor
  · intro g
    have v := shifted_back s t a.le g.le
    have h : Parity.orient b (bend r p q)= -1 := by omega
    exact ⟨h,(e h).mp g⟩
  rintro ⟨h,g⟩
  exact (e h).mpr g

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
