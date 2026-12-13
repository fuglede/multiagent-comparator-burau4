import Proofs.CompassContinuationSwitch

/-! The possible second letters on a descending branch, excluding two explicit coefficient equalities. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

def options (b : Bool) (r p q : Parity.Letter) (w : Walk) :=
  (r.2=p.2 ∧ Parity.orient b (bend r p q)= -1 ∧ depth b p q w 4) ∨
  (r.2≠p.2 ∧ Parity.orient b (disp r p)=1 ∧ depth b p q w 5)

theorem second_iff (red : FreeGroup.IsReduced (r::p::q::w))
    (a : height b w<height b (q::w)) (d : height b (p::q::w)<height b (q::w))
    (e : ¬oppositeAt b p q w 2) (f : ¬oppositeAt b p q w 3) :
    height b (r::p::q::w)<height b (p::q::w) ↔ options b r p q w := by
  have t : p.2=q.2 := by
    by_contra n
    exact d.not_ge (switch_rise (FreeGroup.isReduced_cons_cons.mp red).2 n a.le).le
  have l : height b (p::q::w)=height b (q::w)-1 := by
    have := mt (deep_iff d).mp e; omega
  by_cases s : r.2=p.2
  · rw [straight_iff a l s t]
    simp only [options,and_iff_right s,show (r.2≠p.2)=False by exact eq_false (not_not.mpr s),false_and,or_false]
  rw [switch_iff l red s f]
  simp only [options,and_iff_right s,show (r.2=p.2)=False by exact eq_false s,false_and,false_or]

theorem options.four (g : options b r p q w) : depth b p q w 4 := by
  rcases g with ⟨_,_,u⟩|⟨_,_,u⟩
  · exact u
  exact u.mono (by omega)

theorem obstruction (red : FreeGroup.IsReduced (r::p::q::w))
    (a : height b w<height b (q::w)) (d : height b (p::q::w)<height b (q::w))
    (u : height b (r::p::q::w)<height b (p::q::w)) :
    oppositeAt b p q w 2 ∨ oppositeAt b p q w 3 ∨ options b r p q w := by
  by_cases e : oppositeAt b p q w 2
  · exact .inl e
  by_cases f : oppositeAt b p q w 3
  · exact .inr (.inl f)
  exact .inr (.inr ((second_iff red a d e f).mp u))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
