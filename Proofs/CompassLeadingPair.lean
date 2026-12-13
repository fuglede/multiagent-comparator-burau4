import Proofs.CompassDescentCriterion

/-! On a strictly increasing end the first coordinate stores the negatives of two coefficients. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

def topPair (b : Bool) (w : Walk) : ℤ × ℤ :=
  (Descent.edge b w,(observed b w).coeff (height b w-1))

def stored (f : R) (a : ℤ × ℤ) := ∃ i, Jet f i (-a.1) (-a.2) ∧ a.1≠0

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}
variable {f : R} {a d : ℤ × ℤ}

theorem stored.shift (s : stored f a) (k : ℤ) : stored (T k*f) a := by
  obtain ⟨i,u,n⟩ := s
  exact ⟨_,u.shift k,n⟩

theorem stored.unique (s : stored f a) (t : stored f d) : a=d := by
  obtain ⟨i,u,n⟩ := s
  obtain ⟨j,r,h⟩ := t
  obtain rfl := (u.mark.peak (neg_ne_zero.mpr n)).unique (r.mark.peak (neg_ne_zero.mpr h))
  exact Prod.ext (neg_injective (u.mark.coeff.symm.trans r.mark.coeff))
    (neg_injective (u.next.symm.trans r.next))

theorem stored.nonzero (s : stored f a) : f≠0 := by
  obtain ⟨i,u,n⟩ := s
  exact (u.mark.peak (neg_ne_zero.mpr n)).ne

theorem save (u : Col.Cap (f+observed b w) (height b w-2)) : stored f (topPair b w) := by
  have g : Jet (-observed b w) (height b w) (-(topPair b w).1) (-(topPair b w).2) :=
    ⟨⟨(measured b w).cap.neg,by simp [topPair,Descent.edge]⟩,by simp [topPair]⟩
  refine ⟨height b w,?_,extreme_ne _ _⟩
  simpa only [add_neg_cancel_right,zero_add] using (under u).add g



theorem strict_save (l : height b w<height b (p::w)) :
    stored (leadX b p w) (topPair b (p::w)) := by
  have g : height b (Parity.opposite p::p::w)<height b (p::w) := by
    rw [back_height]; exact l
  have t := drop_iff.mp g
  have e : changeDir (Parity.opposite p) p=true := by
    cases a : p.2 <;> simp [changeDir,Parity.opposite,Crest.flip,a,sign]
  have z : Parity.orient b (disp (Parity.opposite p) p)=0 := by
    simp [Parity.orient,disp,Parity.opposite,power]
  rw [incoming,e,z,show ∀ x : Col, (pivot true 0 x).y=x.x by
    intro x; simp [pivot,Col.change]] at t
  exact save t

theorem rises (a : succeeds b (p::w)=true) : height b w<height b (p::w) := by
  obtain ⟨i,j,x,y,h⟩ := rise a
  rw [(measured _ _).unique x,(measured _ _).unique y]; exact h
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
