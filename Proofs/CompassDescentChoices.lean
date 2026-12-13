import Proofs.CompassDescentOppose

/-! Three alternatives for a second consecutive failure of weak growth. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

def choices (b : Bool) (r p q : Parity.Letter) (w : Walk) :=
  let j := Parity.orient b (bend r p q)
  let k := Parity.orient b (disp r p)
  (r.2=p.2 ∧ j= -1 ∧ still b q w) ∨
  (r.2=p.2 ∧ j<0 ∧ agrees b j p q w) ∨
  (r.2≠p.2 ∧ ((0<k ∧ triple b p q w) ∨ (k<0 ∧ opposes b (k-1) p q w)))

theorem second_loss (red : FreeGroup.IsReduced (r::p::q::w)) (u : holds q w)
    (l : height b (p::q::w)<height b (q::w))
    (v : ¬holds r (p::q::w)) : choices b r p q w := by
  by_cases a : height (!b) (r::p::q::w)<height (!b) (p::q::w)
  · obtain ⟨s,g,h⟩ := (rebound_iff red u l).mp a
    exact .inl ⟨s,by cases b <;> simp [Parity.orient] at * <;> omega,h⟩
  have d : height b (r::p::q::w)<height b (p::q::w) := by
    by_contra! h
    apply v
    intro i
    rcases show i=b ∨ i=(!b) by cases b <;> cases i <;> decide with rfl|rfl
    · exact h
    exact le_of_not_gt a
  by_cases s : r.2=p.2
  · have t := (transfer (FreeGroup.isReduced_cons_cons.mp red).2 u l).1
    have e := straight_agrees s t (u b) d.le
    exact .inr (.inl ⟨s,by have := e.height_eq; omega,e⟩)
  refine .inr (.inr ⟨s,?_⟩)
  rcases lt_or_gt_of_ne (switch_data red s b).1 with h|h
  · exact .inr ⟨h,switch_negative red s d.le h⟩
  exact .inl ⟨h,switch_positive red s d.le h⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
