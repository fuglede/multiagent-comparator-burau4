import Proofs.CompassDescentChoices

/-! Alternatives stated in terms of actual extreme coefficients of a single matrix entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def edge (b : Bool) (w : Walk) := (observed b w).coeff (height b w)

variable {b : Bool} {r p q : Parity.Letter} {w : Walk} {k : ℤ}

theorem extreme (b : Bool) (w : Walk) : Mark (observed b w) (height b w) (edge b w) :=
  ⟨(measured _ _).cap,rfl⟩

theorem extreme_ne (b : Bool) (w : Walk) : edge b w ≠ 0 := coeff_ne (measured _ _)

theorem higher_zero {x : R} {h : ℤ} (a : Col.Cap x (h-1)) : x.coeff h=0 :=
  (show Mark x (h-1) _ from ⟨a,rfl⟩).above h (by omega)

theorem agrees.coeff (a : agrees b k p q w) :
    edge b (p::q::w)=edge b (q::w) := by
  have t := ((extreme b (q::w)).shift k).coeff
  have g := higher_zero a
  unfold edge
  rw [a.height_eq]
  simp at g
  rw [mul_comm _ (T k),t,edge] at g
  omega

theorem opposes.coeff (a : opposes b k p q w) :
    edge b (p::q::w)= -edge b (q::w) := by
  have t := ((extreme b (q::w)).shift k).coeff
  have g := higher_zero a
  unfold edge
  rw [a.height_eq]
  simp at g
  rw [mul_comm _ (T k),t,edge] at g
  omega

theorem still.coeff (a : still b q w) : edge b w=edge b (q::w) := by
  have t := higher_zero a
  unfold edge
  rw [a.flat]
  simp at t; omega



theorem choices.cost (a : choices b r p q w) :
    (height b w=height b (q::w) ∧ edge b w=edge b (q::w)) ∨
    edge b (p::q::w)=edge b (q::w) ∨
    (height b (p::q::w)+2 ≤ height b (q::w) ∧
      edge b (p::q::w)= -edge b (q::w)) := by
  rcases a with ⟨_,_,t⟩|⟨_,_,t⟩|⟨_,⟨_,t⟩|⟨g,t⟩⟩
  · exact .inl ⟨t.flat,t.coeff⟩
  · exact .inr (.inl t.coeff)
  · exact .inr (.inl (agree_low t).coeff)
  exact .inr (.inr ⟨by have := t.height_eq; omega,t.coeff⟩)

theorem choices.shallow (a : choices b r p q w)
    (n : height b w<height b (q::w))
    (l : height b (p::q::w)+1=height b (q::w)) : triple b p q w := by
  rcases a with ⟨_,_,t⟩|⟨_,_,t⟩|⟨_,⟨_,t⟩|⟨g,t⟩⟩
  · exact (n.ne t.flat).elim
  · have := t.height_eq
    rw [show Parity.orient b (bend r p q)= -1 by omega] at t
    exact agrees_triple t
  · exact t
  have := t.height_eq; omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
