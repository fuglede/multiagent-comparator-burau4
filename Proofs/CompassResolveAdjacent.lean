import Proofs.CompassResolveBoundary

/-! No nonzero power at a proposed level can connect two admissible tails. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

variable {q t : Modulus} {i j r k l m : ℤ} {x y : F2}

def Candidate (i : ℤ) (x : F2) := Tail i x ∨
    ∃ j k, Balanced (frontCol j k x) ∧ |i-j|=1

theorem Candidate.different (a : Candidate i y) (b : BothQuiet (frontCol i k x)) :
    output x ≠ output y := by
  intro e
  rcases a with (rfl|⟨j,l,p,s⟩)|⟨j,l,p,s⟩
  · exact distinct b.1 e
  · obtain ⟨rfl,_⟩ := identify p b e
    simp at s
  obtain ⟨rfl,_⟩ := identify p.recognize b e
  simp at s

theorem Candidate.isolate (a : Candidate i x) (b : Candidate i y) (nz : k≠0) :
    output (generator i k*x) ≠ output y := by
  intro e
  by_cases s : Tail i x
  · exact b.different (s.quiet nz) e
  by_cases t : Tail i y
  · have g := output_mul e (generator i k)⁻¹
    rw [inv_mul_cancel_left,gen_inv] at g
    exact a.different (t.quiet (neg_ne_zero.mpr nz)) g.symm
  obtain ⟨j,l,p,u⟩ := a.resolve_left s
  obtain ⟨r,m,q,v⟩ := b.resolve_left t
  have h : Escaped (frontCol i k (generator i k*x)) := by
    rw [more_col i j k l]
    exact p.after _ (by rwa [abs_power]) (by omega)
  rw [col_change i r k m e] at h
  exact q.input _ (by rwa [abs_power]) h

theorem Candidate.read (a : Candidate i x) (b : Candidate i y)
    (e : output (generator i k*x) = output (generator i l*y)) :
    k=l ∧ output x=output y := by
  have s : generator i k*x=generator i l*(generator i (k-l)*x) := by
    simp only [generator,sub_eq_add_neg,zpow_add,zpow_neg]
    group
  rw [s] at e
  have h := output_cancel _ e
  have t : k-l=0 := by
    by_contra z
    exact a.isolate b z h
  exact ⟨by omega,by simpa [t,generator] using h⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
