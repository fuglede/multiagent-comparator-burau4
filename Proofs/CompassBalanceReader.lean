import Proofs.CompassBalanceTwo

/-! A reusable test for arbitrary freely reduced products of powers at two levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

structure Reader (r u : Bool → ℤ) (C : Col → Prop) : Prop where
  start (d : Bool) : C (view (r d-r (!d)) (crossGen^(r d-r (!d))))
  more (d : Bool) (x : F2) (k : ℤ) : u d ∣ k → k≠0 → C (view (r d-r (!d)) x) →
    C (view (r (!d)-r d) (crossGen^(r (!d)-r d)*(axisGen^k*x)))
  last (i : ℤ) (x : F2) : C (view i x) → X x 2 0 ≠ 0
  nz (d : Bool) : u d ≠ 0

def Read (r : Bool → ℤ) (C : Col → Prop) (d : Bool) (k : ℤ) (x : F2) :=
  ∃ q y, (q=r d ∨ q=r (!d)) ∧ framed (r d) q x = axisGen^k*y ∧ C (view (r d-r (!d)) y)

variable {r u : Bool → ℤ} {C : Col → Prop} {d : Bool} {k : ℤ} {x : F2}

theorem Reader.start_read (p : Reader r u C) (d : Bool) (k : ℤ) :
    Read r C d k (generator (r d) k) :=
  ⟨r (!d),_,.inr rfl,frame_one _ _ _,p.start d⟩

theorem Read.same (h : Read r C d k x) (l : ℤ) :
    Read r C d (l+k) (generator (r d) l*x) := by
  obtain ⟨q,y,t,e,f⟩ := h
  refine ⟨q,y,t,?_,f⟩
  rw [frame_more,sub_self,zpow_zero,one_mul,e,zpow_add,mul_assoc]

theorem Read.switch (h : Read r C d k x) (p : Reader r u C) (t : u d ∣ k) (hk : k≠0)
    (l : ℤ) : Read r C (!d) l (generator (r (!d)) l*x) := by
  obtain ⟨q,y,hq,e,f⟩ := h
  unfold Read
  rw [Bool.not_not]
  refine ⟨q,_,hq.symm,?_,p.more d y k t hk f⟩
  rw [frame_more _ (r d),e]

theorem Read.detect (h : Read r C d k x) (p : Reader r u C) (t : u d ∣ k) (hk : k≠0) :
    ∃ q, (q=r d ∨ q=r (!d)) ∧ X (framed q q x) 2 0 ≠ 0 := by
  obtain ⟨q,y,hq,e,f⟩ := h
  refine ⟨q,hq,?_⟩
  rcases hq with rfl|rfl
  · rw [e,X_mul,axis_matrix]
    simpa [diagonalStep] using p.last _ _ f
  · rw [frame_move (r d) _ _,e]
    exact p.last _ _ (p.more d y k t hk f)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
