import Proofs.CompassMiddleResidue

/-! There is no intermediate width between the reference image and width four. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x : F2} {f : R}

theorem negative_iff : (∃ i : ℤ, (observable x).coeff i < 0) ↔ ¬represents x := by
  constructor
  · rintro ⟨i,e⟩ h
    rw [exact_value h,Modes.slope,← T_zero,AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at e
    change Finsupp.single 0 (1:ℤ) i + Finsupp.single (-1) (1:ℤ) i < 0 at e
    simp only [Finsupp.single_apply] at e
    split_ifs at e <;> omega
  intro h
  obtain ⟨i,j,_,_,n⟩ := opposite_iff.mpr h
  by_contra! a
  exact n.not_ge (mul_nonneg (a i) (a j))

theorem separation {i j : ℤ} (a : f.coeff i≠0) (b : f.coeff j≠0) :
    i-j ≤ width f := by
  obtain ⟨h,l,t,_⟩ := finite_ends (show f≠0 by intro z; simp [z] at a)
  have bound {g : R} {n k : ℤ} (p : Col.Peak g n) (m : g.coeff k ≠ 0) : k≤n := by
    apply WithBot.coe_le_coe.mp
    rw [← show g.degree = (n : WithBot ℤ) from p,ReflectionSupport.degree_eq]
    exact Finset.le_sup (Finsupp.mem_support_iff.mpr m)
  have := bound t.hi a
  have := bound t.lo (k:=-j) (by simpa using b)
  rw [(measure t).2.1]
  omega

theorem gap_iff : 4 ≤ width (observable x) ↔ ¬represents x := by
  constructor
  · intro h t
    rw [width_one t] at h
    omega
  intro h
  obtain ⟨i,e⟩ := negative_iff.mpr h
  obtain ⟨j,r,w⟩ := partner e
  have n : i≠j := by rintro rfl; omega
  have := separation e.ne w.ne'
  have := separation w.ne' e.ne
  omega

theorem faithful_iff_gap :
    Faithful ↔ ∀ x : F2, ¬simple x → 4 ≤ width (observable x) := by
  simp only [faithful_iff_recognize,gap_iff,not_imp_not]

theorem faithful_iff_negative :
    Faithful ↔ ∀ x : F2, ¬simple x → ∃ i : ℤ, (observable x).coeff i < 0 := by
  simp only [faithful_iff_recognize,negative_iff,not_imp_not]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
