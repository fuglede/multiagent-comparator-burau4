import Proofs.CompassDescentPairing

/-! An identity comparing a possible rebound with the previous leading coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

theorem reciprocity (x x' y y' c c' : R)
    (e : x*x' + y*y' = (1+T (-2))*(c*c') + Sides.S) :
    c*(T 1*x' + (C' 0*y' + P*c')) + c'*((C' 0*x+P*c)-c) =
    C' 0*((x+c)*(x'+c')+(y+c)*y' - Sides.S) - c*(x'+c') +
      (T (-1)-T (-2))*(c*c') := by
  have t : T 1*T (-2) = (T (-1) : R) := (T_add _ _).symm
  simp only [C',P,Sides.S,neg_zero,T_zero,mul_one] at e ⊢
  linear_combination -(1+T 1)*e - (c*c')*t

variable {b : Bool} {p q : Parity.Letter} {w : Walk}

theorem reflected (b : Bool) (q : Parity.Letter) (w : Walk) :
    C' 0*leadX b q w + P*observed b (q::w) = observed b w := by
  rw [c_point,leadX]; exact previous_observed _ _ _

theorem advanced (b : Bool) (p q : Parity.Letter) (w : Walk) :
    C' 0*leadY b p q w + P*observed b (q::w) = observed b (p::q::w) := by
  rw [leadY,← incoming_c b p q w,c_point b p]
  exact congrArg Col.c (incoming_step b p q w)

def residual (b : Bool) (p q : Parity.Letter) (w : Walk) :=
  T 1*leadX b q w + observed b (p::q::w)



theorem compare_ends (s : p.2=q.2) (u : holds q w)
    (l : height b (p::q::w) ≤ height b (q::w)) :
    Col.Cap (observed b (q::w)*residual (!b) p q w +
      observed (!b) (q::w)*(observed b w - observed b (q::w)))
        (height b (q::w)+height (!b) (q::w)-1) := by
  let h := height b (q::w)+height (!b) (q::w)
  have a : Col.Cap (leadX b q w+observed b (q::w)) _ := (exposed (u b)).2
  have d : Col.Cap (leadX (!b) q w+observed (!b) (q::w)) _ := (exposed (u (!b))).2
  have f : Col.Cap (leadY b p q w+observed b (q::w)) _ := (Descent.delayed l).2
  have t := span_bound u b
  have z : Col.Cap Sides.S 1 :=
    ((ends_T 1).neg.add (ends_T (-1)).neg (by decide) (by decide)).hi.le
  have g : Col.Cap (C' 0) 1 := ends_reflection.2.2.1.hi.le
  have j := (a.mul d).add (f.mul (narrow_other s u l)) (j:=h-2)
    (by unfold h; omega) (by unfold h; omega)
  have m := g.mul (j.add z.neg (j:=h-2) le_rfl (by unfold h; omega))
  have v := (measured b (q::w)).cap
  have k := (peak_T (-1)).cap.add (peak_T (-2)).cap.neg (j:=-1) le_rfl (by decide)
  have e := reciprocity _ _ _ _ _ _ (pairing s b w)
  rw [advanced,reflected] at e
  rw [residual,e,sub_eq_add_neg,sub_eq_add_neg (T (-1)),sub_eq_add_neg]
  exact (m.add (v.mul d).neg (j:=h-1) (by omega) (by unfold h; omega)).add
    (k.mul (v.mul (measured _ _).cap)) le_rfl (by omega)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
