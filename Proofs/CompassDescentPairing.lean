import Proofs.CompassDescentMatch

/-! Pair the values at opposite ends before and after the first drop. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {p q : Parity.Letter} {w : Walk}

theorem products (v : Col) (o : Orbit v) :
    v.x*v.dual.x + v.y*v.dual.y =
      (1+T (-2))*(v.c*v.dual.c) + Sides.S := by
  have t : T (-2)*T 1 = (T (-1) : R) := (T_add _ _).symm
  have e : T (-2)*(v.c*v.dual.c)=T (-1)*sq v.c := by
    simp only [Col.dual,sq]; rw [mul_left_comm v.c,← mul_assoc,t]
  rw [add_mul,one_mul,e]
  have z := o.norm
  simp only [Col.dual,sq,Sides.S] at z ⊢
  linear_combination z

def leadX (b : Bool) (q : Parity.Letter) (w : Walk) := (Parity.side b (point q w)).x
def leadY (b : Bool) (p q : Parity.Letter) (w : Walk) := (incoming b p q w).y

theorem pairing (s : p.2=q.2) (b : Bool) (w : Walk) :
    leadX b q w*leadX (!b) q w + leadY b p q w*leadY (!b) p q w =
      (1+T (-2))*(observed b (q::w)*observed (!b) (q::w)) + Sides.S := by
  rw [leadY,leadY,straight_input s,straight_input s,mul_mul_mul_comm (T _) _ (T _),← T_add,
      show Parity.orient b (disp p q)+Parity.orient (!b) (disp p q)=0 by
        cases b <;> simp [Parity.orient],T_zero,one_mul,leadX,leadX,c_point,c_point]
  have t := products _ (point_orbit q w)
  cases b
  · exact t
  simpa only [Parity.side,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,mul_comm] using t



theorem span_bound (u : holds q w) (b : Bool) :
    3 ≤ height b (q::w) + height (!b) (q::w) := by
  have t := (point_orbit q w).wide (exposed (u false)).1 (exposed (u true)).1
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem narrow_other (s : p.2=q.2) (u : holds q w)
    (l : height b (p::q::w) ≤ height b (q::w)) :
    Col.Cap (leadY (!b) p q w) (height (!b) (q::w)-1) := by
  have d : changeDir p q=false := by simp [changeDir,s,Crest.flip]
  have c := side_cap u b (Parity.orient b (disp p q))
  have g : (incoming b p q w).dual = incoming (!b) p q w := by
    rw [incoming,incoming,dual_pivot,dual_other,show -Parity.orient b (disp p q)=
      Parity.orient (!b) (disp p q) by cases b <;> simp [Parity.orient]]
  obtain ⟨i,j,f,h,t⟩ := c
  have e := (Descent.delayed l).1
  rw [incoming,d] at e
  have := e.le f
  rw [leadY,← g,incoming,d]
  exact h.mono (by omega)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
