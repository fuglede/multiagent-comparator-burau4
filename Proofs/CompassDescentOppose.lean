import Proofs.CompassDescentSynchronize

/-! Changing sign on a continued descent either forces a triple cancellation or reverses the coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

def opposes (b : Bool) (k : ℤ) (p q : Parity.Letter) (w : Walk) :=
  Col.Cap (observed b (p::q::w)+T k*observed b (q::w)) (k+height b (q::w)-1)

theorem opposes.height_eq {k : ℤ} (a : opposes b k p q w) :
    height b (p::q::w)=k+height b (q::w) := by
  have t := (measured b (q::w)).shift k
  have e := t.neg.after a (by omega)
  rw [add_neg_cancel_right] at e
  exact (measured _ _).unique e

theorem lower_identity {x d : R} {h k : ℤ} (u : Col.Peak d h) (s : k<0)
    (l : Col.Cap (T k*x+d) (h-1)) :
    Col.Cap (T k*(C' 0*x+P*d)+T 1*d) h := by
  have e : T k*(C' 0*x+P*d)+T 1*d = C' 0*(T k*x+d) - d + T k*(P*d) := by
    simp only [C',neg_zero,T_zero,mul_one]; ring
  have a : Col.Cap (C' 0) 1 := ends_reflection.2.2.1.hi.le
  have g : Col.Cap P 1 := ends_reflection.2.2.2.hi.le
  rw [e,sub_eq_add_neg]
  exact ((a.mul l).add u.cap.neg (by omega) le_rfl).add
    ((g.mul u.cap).shift k) le_rfl (by omega)



theorem switch_negative (red : FreeGroup.IsReduced (r::p::q::w)) (n : r.2≠p.2)
    (l : height b (r::p::q::w) ≤ height b (p::q::w))
    (h : Parity.orient b (disp r p)<0) :
    opposes b (Parity.orient b (disp r p)-1) p q w := by
  let k := Parity.orient b (disp r p)
  have f := (Descent.delayed l).2
  rw [(switch_data red n b).2] at f
  have g := lower_identity (measured b (p::q::w)) h f
  rw [reflected] at g
  have u := ((measured b (p::q::w)).shift 1).neg.after g (by omega)
  rw [add_neg_cancel_right] at u
  have j := u.unique ((measured b (q::w)).shift k)
  have v := g.shift (-1)
  rw [mul_add,← mul_assoc,← mul_assoc,← T_add,← T_add,neg_add_cancel,T_zero,one_mul,
    add_comm,show -1+Parity.orient b (disp r p)=k-1 by unfold k; omega] at v
  exact v.mono (by unfold k at *; omega)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
