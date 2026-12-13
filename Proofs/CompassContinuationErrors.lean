import Proofs.CompassGapOrderCut

/-! Two exact identities after turning from a rise into a fall. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

def errorAt (b : Bool) (p q : Parity.Letter) (w : Walk) :=
  (incoming b p q w).y+observed b (q::w)

def depth (b : Bool) (p q : Parity.Letter) (w : Walk) (n : ℤ) :=
  Col.Cap (errorAt b p q w) (height b (q::w)-n)

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem old_error (b : Bool) (p q : Parity.Letter) (w : Walk) :
    T (-1)*leadX b q w + observed b (p::q::w) =
      T (-1)*(leadX b q w+observed b (q::w)) + C' 0*errorAt b p q w := by
  rw [errorAt,refresh_c]; ring

theorem new_error (b : Bool) (p q : Parity.Letter) (w : Walk) :
    T 1*leadX b p (q::w) + observed b (p::q::w) = -(T 2*errorAt b p q w) := by
  have f (v : Col) : T 1*(Col.step v).x+(Col.step v).c= -(T 2*(v.y+v.c)) := by
    have r : T (2:ℤ)=(T 1:R)*T 1 := by rw [← T_add]; rfl
    simp only [Col.step,Col.pair,mirror,B,P,C',Sides.S,neg_zero,T_zero,mul_one,one_mul,r]
    linear_combination -(v.y+(T 1+T (-1)+1)*v.c)*Col.unit_T
  have t := f (incoming b p q w)
  rw [incoming_step,← c_point,incoming_c] at t
  exact t

theorem active_old (a : height b w<height b (q::w)) :
    Col.Cap (leadX b q w+observed b (q::w)) (height b (q::w)-2) := by
  have g : height b (Parity.opposite q::q::w)<height b (q::w) := by
    rw [back_height]; exact a
  have t := drop_iff.mp g
  have e : changeDir (Parity.opposite q) q=true := by
    cases z : q.2 <;> simp [changeDir,Parity.opposite,Crest.flip,z,sign]
  have z : Parity.orient b (disp (Parity.opposite q) q)=0 := by
    simp [Parity.orient,disp,Parity.opposite,power]
  rw [incoming,e,z,show ∀ x : Col, (pivot true 0 x).y=x.x by
    intro x; simp [pivot,Col.change]] at t
  exact t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
