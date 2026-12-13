import Proofs.CompassDescentBridge

/-! The copied entry returns with a shift given by a second difference. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def bend (r p q : Parity.Letter) := disp r p - disp p q

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem copied (e : r.2=p.2) (f : p.2=q.2) :
    (incoming b r p (q::w)).y =
      T (Parity.orient b (bend r p q))*(Parity.side b (point q w)).x := by
  have g : changeDir r p=false := by simp [changeDir,e,Crest.flip]
  have h : changeDir p q=false := by simp [changeDir,f,Crest.flip]
  rw [incoming,point_move,side_move,g,h]
  change T (Parity.orient b (disp r p)) *
    (T (-Parity.orient b (disp p q))*(Parity.side b (point q w)).x) = _
  rw [← mul_assoc,← T_add]
  congr 2
  cases b <;> simp [Parity.orient,bend] <;> omega

theorem Bridge.shift (a : Bridge r p q w) (b : Bool) :
    height b (p::q::w)=Parity.orient b (bend r p q)+height b (q::w) := by
  have f := (exposed (a.up b)).1.shift (Parity.orient b (bend r p q))
  have g := (Descent.delayed (a.fall b)).1
  rw [copied a.like.1 a.like.2] at g
  exact g.unique f

theorem Bridge.unit (a : Bridge r p q w) :
    |r.1 - 2*p.1 + q.1|=1 ∧ size (p::q::w)=size (q::w) := by
  obtain ⟨b,h⟩ := a.dip
  have t := (transfer (FreeGroup.isReduced_cons_cons.mp a.reduced).2 a.up h).2
  rw [a.shift] at t
  constructor
  · rw [abs_eq_max_neg]
    simp only [bend,disp,a.like.1,Parity.orient,power] at t
    split_ifs at t <;> omega
  rw [size,a.shift,a.shift,size]
  simp [Parity.orient]; omega

theorem Bridge.minus (a : Bridge r p q w)
    (h : height b (p::q::w)<height b (q::w)) :
    Parity.orient b (bend r p q)= -1 := by
  have t := (transfer (FreeGroup.isReduced_cons_cons.mp a.reduced).2 a.up h).2
  rw [a.shift] at t
  cases b <;> simp [Parity.orient] at * <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
