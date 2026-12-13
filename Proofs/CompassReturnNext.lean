import Proofs.CompassReturnErrors

/-! Criteria for matching the next incoming coordinate with the observation at a second decrease. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem shift_match {x y : R} {i l s : ℤ} (e : Mark (T k*x) i t) (u : Mark y l a)
    (x0 : t≠0) (y0 : a≠0) (z : Col.Cap (T s*x+y) (l-1)) :
    t= -a ∧ s-k+i=l := by
  have v := e.shift (s-k)
  rw [← mul_assoc,← T_add,sub_add_cancel] at v
  have p := (u.peak y0).neg.after z (by omega)
  rw [add_neg_cancel_right] at p
  have d := (v.peak x0).unique p
  rw [d] at v
  refine ⟨?_,d⟩
  have n : Mark (T s*x+y) (l-1) _ := ⟨z,rfl⟩
  have := (v.add u).coeff.symm.trans (n.above l (by omega))
  omega

theorem Data.copy (u : Data b p q w k h j a t m n f)
    (d : height b (p::q::w)<height b (q::w)) :
    Mark (T k*(Parity.side b (point p (q::w))).y) h (-a) := by
  have g : (Parity.side b (point p (q::w))).y=(incoming b p q w).x := by
    rw [← incoming_step]; rfl
  have z := smaller (negative u.c).mark u.other.cap (by have := u.bound d; omega)
  rw [add_comm,add_neg_cancel_right] at z
  rw [g]; exact z

theorem Data.like (u : Data b p q w k h j a t m n f)
    (d : height b (p::q::w)<height b (q::w)) (s : r.2=p.2)
    (l : height b (r::p::q::w)<height b (p::q::w)) {i g : ℤ}
    (c : Mark (observed b (p::q::w)) i g) (ng : g≠0) :
    g=a ∧ Parity.orient b (disp r p)-k+h=i := by
  have x := (Descent.delayed l.le).2
  rw [straight_input s,(measured _ _).unique (c.peak ng)] at x
  obtain ⟨m,y⟩ := shift_match (u.copy d) c (neg_ne_zero.mpr u.ne) ng x
  exact ⟨by omega,y⟩

theorem against (red : FreeGroup.IsReduced (r::p::q::w)) (s : r.2≠p.2)
    (l : height b (r::p::q::w)<height b (p::q::w)) {i g : ℤ}
    (c : Mark (observed b (p::q::w)) i g) (ng : g≠0)
    (x : Mark (T 1*leadX b p (q::w)) j t) (nt : t≠0) :
    t= -g ∧ Parity.orient b (disp r p)-1+j=i := by
  have z := (Descent.delayed l.le).2
  rw [(switch_data red s b).2,(measured _ _).unique (c.peak ng)] at z
  exact shift_match x c nt ng z

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
