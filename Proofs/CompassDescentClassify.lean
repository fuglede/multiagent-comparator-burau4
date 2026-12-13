import Proofs.CompassDescentRemainder

/-! A classification of a one-step passage by a unit second difference and three cancelled terms. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem close_down (u : holds q w) (s : r.2=p.2) (t : p.2=q.2)
    (a : agrees b (Parity.orient b (bend r p q)) p q w) :
    height b (r::p::q::w) ≤ height b (p::q::w) := by
  let k := Parity.orient b (bend r p q)
  have f := (exposed (u b)).2.shift k
  have g : Col.Cap ((incoming b r p (q::w)).y+observed b (p::q::w))
      (height b (p::q::w)-1) := by
    have e := f.add a (j:=k+height b (q::w)-1) (by omega) le_rfl
    rw [mul_add,show ∀ x y z : R, x+y+(z-y)=x+z by intros; ring] at e
    rw [copied s t,a.height_eq]; exact e
  have z := (measured b (p::q::w)).cap.shift (-1)
  have c : Col.Cap (C' 0) 1 := ends_reflection.2.2.1.hi.le
  apply (measured _ _).le
  rw [refresh_c]; exact (c.mul g).add z (by omega) (by omega)

def triple (b : Bool) (p q : Parity.Letter) (w : Walk) :=
  Col.Cap ((incoming b p q w).y+observed b (q::w)) (height b (q::w)-3)

theorem bridge_iff (red : FreeGroup.IsReduced (r::p::q::w)) (u : holds q w) :
    Bridge r p q w ↔ r.2=p.2 ∧ p.2=q.2 ∧
      ∃ b, Parity.orient b (bend r p q)= -1 ∧ triple b p q w := by
  constructor
  · intro a
    obtain ⟨b,e⟩ := a.dip
    exact ⟨a.like.1,a.like.2,b,a.minus e,a.third e⟩
  rintro ⟨s,t,b,e,g⟩
  have a := agree_low g
  have j := a.height_eq
  have v := other_agrees u t (b:=b) (p:=p) (by omega)
  refine ⟨red,u,fun d => close_down u s t ?_⟩
  rcases show d=b ∨ d=(!b) by cases b <;> cases d <;> decide with rfl|rfl
  · rwa [e]
  have z : Parity.orient (!b) (bend r p q)=1 := by
    cases b <;> simp [Parity.orient] at * <;> omega
  rwa [z]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
