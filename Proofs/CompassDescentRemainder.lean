import Proofs.CompassDescentThird

/-! When three coefficients cancel, both ends of the new entry agree with a single shift. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

def agrees (b : Bool) (k : ℤ) (p q : Parity.Letter) (w : Walk) :=
  Col.Cap (observed b (p::q::w)-T k*observed b (q::w)) (k+height b (q::w)-1)

theorem agrees.height_eq {k : ℤ} (a : agrees b k p q w) :
    height b (p::q::w)=k+height b (q::w) := by
  have t := (measured b (q::w)).shift k
  have e := t.after a (by omega)
  rw [sub_add_cancel] at e
  exact (measured _ _).unique e

theorem agree_low (t : Col.Cap ((incoming b p q w).y+observed b (q::w))
    (height b (q::w)-3)) : agrees b (-1) p q w := by
  rw [agrees,refresh_c,add_sub_cancel_right]
  have u : Col.Cap (C' 0) 1 := ends_reflection.2.2.1.hi.le
  exact (u.mul t).mono (by omega)

theorem agree_high (t : Col.Cap (incoming b p q w).y (height b (q::w)-1)) :
    agrees b 1 p q w := by
  have u : Col.Cap (C' 0) 1 := ends_reflection.2.2.1.hi.le
  have z := (measured b (q::w)).cap
  have f : ∀ x y : R, C' 0*(x+y)+T (-1)*y-T 1*y = C' 0*x+y+T (-1)*y := by
    intro x y
    simp only [C',neg_zero,T_zero,mul_one]; ring
  rw [agrees,refresh_c,f]
  exact ((u.mul t).add z (j:=height b (q::w)) (by omega) le_rfl).add
    (z.shift (-1)) (by omega) (by omega)

theorem other_agrees (u : holds q w) (s : p.2=q.2)
    (e : height b (p::q::w)<height b (q::w)) : agrees (!b) 1 p q w := by
  have d : changeDir p q=false := by simp [changeDir,s,Crest.flip]
  have t := (Descent.delayed e.le).1
  obtain ⟨m,n,x,y,g⟩ := side_cap u b (Parity.orient b (disp p q))
  rw [incoming,d] at t
  have := t.le x
  apply agree_high
  rw [incoming,d,show Parity.orient (!b) (disp p q)= -Parity.orient b (disp p q)
    by cases b <;> simp [Parity.orient],← dual_other b,← dual_pivot]
  exact y.mono (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
