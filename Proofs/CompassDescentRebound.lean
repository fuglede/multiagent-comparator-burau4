import Proofs.CompassDescentReciprocity

/-! A change in the falling end occurs precisely when the original leading term did not change. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def still (b : Bool) (q : Parity.Letter) (w : Walk) :=
  Col.Cap (observed b w - observed b (q::w)) (height b (q::w)-1)

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem still.flat (a : still b q w) :
    height b w = height b (q::w) := by
  have t := (measured b (q::w)).after a (by omega)
  rw [sub_add_cancel] at t
  exact (measured _ _).unique t

theorem residual_iff (s : p.2=q.2) (u : holds q w)
    (l : height b (p::q::w) ≤ height b (q::w)) :
    Col.Cap (residual (!b) p q w) (height (!b) (q::w)-1) ↔ still b q w := by
  have g := compare_ends s u l
  let h := height b (q::w)+height (!b) (q::w)-1
  constructor
  · intro a
    have e := g.add ((measured b (q::w)).cap.mul a).neg le_rfl (j:=h) (by unfold h; omega)
    rw [add_comm _ (observed (!b) _ * _),add_neg_cancel_right] at e
    exact cap_cancel (measured (!b) (q::w)) e (by unfold h; omega)
  intro a
  have e := g.add ((measured (!b) (q::w)).cap.mul a).neg le_rfl (j:=h) (by unfold h; omega)
  rw [add_neg_cancel_right] at e
  exact cap_cancel (measured b (q::w)) e (by unfold h; omega)



theorem shifted_back (s : r.2=p.2) (t : p.2=q.2)
    (u : height b w ≤ height b (q::w))
    (l : height b (r::p::q::w) ≤ height b (p::q::w)) :
    height b (p::q::w)=Parity.orient b (bend r p q)+height b (q::w) := by
  have f := (exposed u).1.shift (Parity.orient b (bend r p q))
  have g := (Descent.delayed l).1
  rw [copied s t] at g
  exact g.unique f

theorem rebound_iff (red : FreeGroup.IsReduced (r::p::q::w)) (u : holds q w)
    (l : height b (p::q::w)<height b (q::w)) :
    height (!b) (r::p::q::w)<height (!b) (p::q::w) ↔
      r.2=p.2 ∧ Parity.orient (!b) (bend r p q)=1 ∧ still b q w := by
  obtain ⟨t,h⟩ := transfer (FreeGroup.isReduced_cons_cons.mp red).2 u l
  have e (s : r.2=p.2) (g : Parity.orient (!b) (bend r p q)=1) :
      height (!b) (r::p::q::w)<height (!b) (p::q::w) ↔ still b q w := by
    rw [drop_iff,copied s t,g,h,show ∀ x : ℤ, x+1-2=x-1 by intros; omega]
    exact residual_iff t u l.le
  constructor
  · intro j
    have s : r.2=p.2 := by
      by_contra n
      exact j.not_ge (switch_rise red n (by omega : height (!b) (q::w) ≤ height (!b) (p::q::w))).le
    have a := shifted_back s t (u (!b)) j.le
    have g : Parity.orient (!b) (bend r p q)=1 := by omega
    exact ⟨s,g,(e s g).mp j⟩
  rintro ⟨s,g,d⟩
  exact (e s g).mpr d
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
