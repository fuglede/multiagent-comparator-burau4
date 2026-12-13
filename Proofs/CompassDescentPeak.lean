import Proofs.CompassDescentLocal

/-! A reduced pair cannot have a simultaneous local maximum at the two Laurent ends. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem back (p : Parity.Letter) (w : Walk) : Y (Parity.opposite p::p::w)=Y w := by
  obtain ⟨i,d⟩ := p
  have t : sign (!d)= -sign d := by cases d <;> decide
  rw [Parity.opposite,Y_cons,Y_cons,t,← gen_inv,inv_mul_cancel_left]

theorem back_height (b : Bool) (p : Parity.Letter) (w : Walk) :
    height b (Parity.opposite p::p::w)=height b w := by
  rw [height,observed,back]; rfl

theorem peak_iff (a : holds q w) :
    (∀ b, height b (p::q::w) ≤ height b (q::w)) ↔ Parity.opposite p=q := by
  constructor
  · intro l
    have d : holds (Parity.opposite p) (p::q::w) := by
      intro b; rw [back_height]; exact l b
    exact head_eq d a (by rw [back])
  intro e b
  have g : Parity.opposite q=p := by rw [← e]; simp [Parity.opposite]
  rw [← g,back_height]
  exact a b

theorem escape (r : FreeGroup.IsReduced (p::q::w)) (a : holds q w) :
    ∃ b, height b (q::w) < height b (p::q::w) := by
  by_contra! h
  have g := (peak_iff a).mp h
  obtain ⟨i,d⟩ := p
  subst q
  have t := (FreeGroup.isReduced_cons_cons.mp r).1 rfl
  cases d <;> contradiction

theorem switch_rise (r : FreeGroup.IsReduced (p::q::w)) (e : p.2≠q.2)
    (a : height b w ≤ height b (q::w)) : height b (q::w) < height b (p::q::w) := by
  by_contra! f
  have s : (Parity.opposite p).2=q.2 := by
    unfold Parity.opposite
    cases t : p.2 <;> cases u : q.2 <;> simp [t,u] at e ⊢
  have g : Parity.opposite p=q := same_sign_level
    (v:=p::q::w) (by rw [back_height]; exact f) a s (by rw [back])
  exact e ((FreeGroup.isReduced_cons_cons.mp r).1 (show p.1=q.1 by rw [← g]; rfl))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
