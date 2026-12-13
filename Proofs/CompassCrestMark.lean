import Proofs.CompassFlankCriterion

/-! A degree bound with the coefficient at the bound, allowing zero. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col ReflectionSupport

structure Mark (f : R) (i a : ℤ) : Prop where
  cap : Col.Cap f i
  coeff : f.coeff i = a

variable {f g : R} {i j a b r : ℤ}

theorem Mark.of_top (t : Top f i a r) : Mark f i a := by
  refine ⟨?_,t.first⟩
  rw [Col.Cap,degree_eq]
  apply Finset.sup_le
  intro n hn
  apply WithBot.coe_le_coe.mpr
  by_contra! h
  exact Finsupp.mem_support_iff.mp hn (t.above n h)

theorem Mark.above (m : Mark f i a) (n : ℤ) (h : i < n) : f.coeff n = 0 := by
  by_contra h'
  have e : (n : WithBot ℤ) ≤ f.degree := by
    rw [degree_eq]; exact Finset.le_sup (Finsupp.mem_support_iff.mpr h')
  exact h.not_ge (WithBot.coe_le_coe.mp (e.trans m.cap))

theorem Mark.peak (m : Mark f i a) (ha : a≠0) : Col.Peak f i := by
  refine le_antisymm m.cap ?_
  rw [degree_eq]
  exact Finset.le_sup (Finsupp.mem_support_iff.mpr (m.coeff.symm ▸ ha))

theorem Mark.pad (m : Mark f i a) (h : i < j) : Mark f j 0 :=
  ⟨m.cap.mono h.le,m.above j h⟩

theorem Mark.add (m : Mark f i a) (n : Mark g i b) : Mark (f+g) i (a+b) :=
  ⟨m.cap.add n.cap le_rfl le_rfl,by simp [m.coeff,n.coeff]⟩

theorem Mark.mul (m : Mark f i a) (n : Mark g j b) : Mark (f*g) (i+j) (a*b) := by
  refine ⟨m.cap.mul n.cap,?_⟩
  rw [coeff_mul_top m.above n.above _ (by omega),show i+j-i=j by omega,
    n.above (i+j-(i-1)) (by omega),m.coeff,n.coeff,mul_zero,add_zero]

theorem Mark.shift (m : Mark f i a) (k : ℤ) : Mark (T k*f) (k+i) a := by
  simpa only [one_mul] using (Mark.of_top (top_T k)).mul m

theorem mark_zero (i : ℤ) : Mark 0 i 0 := ⟨cap_zero i,by simp⟩
theorem mark_one : Mark 1 0 1 := by simpa using Mark.of_top (top_T 0)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
