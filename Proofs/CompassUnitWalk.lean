import Proofs.CompassUnitAdvance

/-! All walks rising by one at every suffix satisfy the coefficient gap at that end. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess
noncomputable section

def uniform (b : Bool) (w : Walk) :=
  ∀ u p v, w=u++p::v → height b (p::v)=height b v+1

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {x : Col} {h : ℤ}

theorem first_step (u : x.x=0) (t : x.y=0) (c : Mark x.c h 1) :
    Ordered (Col.step x) (h+1) := by
  have f : Col.Cap (defect x) h := by rw [defect,t,mul_zero,zero_add]; exact c.cap
  have d := step_mark c f
  refine ⟨0,h+1,d,.inl u,?_,(active_cap f).mono (by omega)⟩
  rw [show (Col.step x).y=0 from u,mul_zero,zero_add]
  exact ⟨_,d,by decide⟩

theorem single (b : Bool) (p : Parity.Letter) :
    Ordered (Parity.side b (point p [])) (height b [p]) := by
  rw [point_start,first_rise,Descent.height,(observed_empty _).high_eq]
  cases b
  · exact first_step (x:=Gate.origin) rfl rfl mark_one
  simp only [Parity.side,ite_true,dual_step]
  obtain ⟨u,t,_⟩ := start_side true
  apply first_step u t
  simpa [Parity.side,Gate.origin,Col.dual] using Mark.of_top (top_T 1)

theorem Ordered.next (a : Ordered x h) (d : Bool) (k : ℤ)
    (l : Col.Peak (Col.step (pivot d k x)).c (h+1)) :
    Ordered (Col.step (pivot d k x)) (h+1) := by
  obtain ⟨s,j,t⟩ := a
  cases d
  · exact t.straight (t.y.lower (v:=pivot false k x) t.c rfl l)
  exact t.switched (t.active.lower (v:=pivot true k x) t.c rfl l)

theorem uniform.tail (a : uniform b (p::v)) : uniform b v :=
  fun u r w e => a (p::u) r w (congrArg (p :: ·) e)

theorem uniform.ordered (a : uniform b (p::v)) :
    Ordered (Parity.side b (point p v)) (height b (p::v)) := by
  induction v generalizing p with
  | nil => exact single _ _
  | cons q v ih =>
    have t := point_height b p (q::v)
    rw [point_move,side_move,a [] p _ rfl] at t ⊢
    exact (ih a.tail).next _ _ t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
