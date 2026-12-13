import Proofs.CompassMiddleMinus

/-! The single turn fixes both first moments after shifting the negative eigenform. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate Pole
variable {x : F2} {p q : R}

def atTurn (x : F2) := observable x=observable (axisGen*crossGen)

structure Turn (x : F2) (p q : R) : Prop where
  base : V x=1
  scalar : atTurn x
  up : Col.plus (tailCol x)=Resolve.weight*p
  down : Col.minus (tailCol x)=T (-1)*(Resolve.weight*q)
  a : mom 0 p=1
  b : mom 0 q=1

theorem turn_exists (e : V x=1) (t : atTurn x) : ∃ p q, Turn x p q := by
  obtain ⟨p,_,m,a,_,b,hp,_,hm⟩ := factors (based e)
  refine ⟨p,T 1*m,e,t,a,?_,hp,?_⟩
  · rw [b,mul_left_comm Resolve.weight,← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul]
  rw [(moments_mul _ _).1,mom_t,hm,pow_zero,one_mul]

theorem Turn.derivatives (h : Turn x p q) : mom 1 p=2 ∧ mom 1 q=2 := by
  have v := based h.base
  have a := congrArg (mom 1) h.up
  have b := congrArg (mom 1) h.down
  have f : Col.flat (tailCol x)=_ := h.scalar
  rw [single_turn] at f
  have c := congrArg (mom 1) f
  norm_num [Col.plus,Col.flat,Col.minus,Resolve.weight,mom_t,m_one,m_zero,(moments_mul _ _).1,
    (moments_mul _ _).2,v.snd,v.last,h.a,h.b] at a b c
  omega

theorem Turn.alternating (h : Turn x p q) : alt 1 p+alt 1 q=0 := by
  have e := alt_tie x
  have u : alt 0 (Col.plus (tailCol x))= -alt 0 (Col.minus (tailCol x)) := by
    norm_num [Col.plus,Col.minus,(alt_mul _ _).1,alt_T,Pole.parity,
      alt_vanish (tail_orbit x).left,alt_vanish (tail_orbit x).right]
  rw [h.up,h.down] at e u
  norm_num [Resolve.weight,(alt_mul _ _).1,(alt_mul _ _).2.1,alt_T,Pole.parity] at e u
  omega

theorem Turn.pair (h : Turn x p q) : sq p+sq q=1+sq tri := by
  obtain ⟨d,r⟩ := tiles sharp
  have e : sq (Col.flat (tailCol x))=sq tile := (congrArg sq h.scalar).trans r.norm
  have a := tri_pair (based h.base) h.up (m:=T (-1)*q)
    (by rw [h.down,mul_left_comm]) e
  rwa [sq_shift] at a

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
