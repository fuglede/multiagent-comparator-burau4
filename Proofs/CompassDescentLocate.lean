import Proofs.CompassDescentCoefficient

/-! Locate the last weak climb before a prescribed pair of failures. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def falling : Walk → Walk → Prop
  | [], _ => True
  | p::u, v => ¬holds p (u++v) ∧ falling u v

def atTurn (b : Bool) (r p q : Parity.Letter) (w : Walk) : Prop :=
  holds q w ∧ p.2=q.2 ∧
  Col.Cap ((incoming b p q w).y+observed b (q::w)) (height b (q::w)-2) ∧
  agrees (!b) 1 p q w ∧ choices b r p q w

def located (w : Walk) : Prop :=
  ∃ (u : Walk) (r p q : Parity.Letter) (v : Walk) (b : Bool),
    w=u++r::p::q::v ∧ falling u (r::p::q::v) ∧ ¬holds r (p::q::v) ∧ atTurn b r p q v

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem atTurn.of_losses (red : FreeGroup.IsReduced (r::p::q::w)) (u : holds q w)
    (l : ¬holds p (q::w)) (v : ¬holds r (p::q::w)) : ∃ b, atTurn b r p q w := by
  unfold holds at l
  push Not at l
  obtain ⟨b,h⟩ := l
  have t := (transfer (FreeGroup.isReduced_cons_cons.mp red).2 u h).1
  exact ⟨b,u,t,drop_iff.mp h,other_agrees u t h,second_loss red u h v⟩

theorem located.cons (a : located w) (g : ¬holds r w) : located (r::w) := by
  obtain ⟨u,i,j,k,v,d,rfl,f,x,y⟩ := a
  exact ⟨r::u,i,j,k,v,d,rfl,⟨g,f⟩,x,y⟩

theorem locate (red : FreeGroup.IsReduced (r::p::w)) (g : ¬holds r (p::w))
    (h : ¬holds p w) : located (r::p::w) := by
  induction w generalizing r p with
  | nil => exact (h (fun b => by rw [first_rise]; omega)).elim
  | cons q w ih =>
    by_cases u : holds q w
    · obtain ⟨b,a⟩ := atTurn.of_losses red u h g
      exact ⟨[],r,p,q,w,b,rfl,True.intro,g,a⟩
    exact (ih (FreeGroup.isReduced_cons_cons.mp red).2 h u).cons g

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
