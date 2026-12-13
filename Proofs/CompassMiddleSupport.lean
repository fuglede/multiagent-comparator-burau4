import Proofs.CompassMiddleNorm

/-! Integral constant coefficients force singleton supports in the binary equation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {f g : R}

theorem card_pos (e : mom 0 f=1) : 0 < f.coeff.support.card := by
  apply Finset.card_pos.mpr
  apply Finsupp.support_nonempty_iff.mpr
  intro z
  have t := AddMonoidAlgebra.coeff_eq_zero.mp z
  simp [t] at e

theorem single (e : mom 0 f=1) (c : f.coeff.support.card≤1) : ∃ k : ℤ, f=T k := by
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp (c.antisymm (card_pos e))
  have hs : f = AddMonoidAlgebra.single k (f.coeff k) := by
    apply LaurentPolynomial.ext
    intro i
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases h : i=k
    · simp [h]
    have z : f.coeff i=0 := Finsupp.notMem_support_iff.mp (by simp [hk,h])
    simp [z,Ne.symm h]
  rw [single_eq_C_mul_T] at hs
  have t : f=f.coeff k • (T k:R) := by simpa [zsmul_eq_mul] using hs
  have u : f.coeff k = 1 := by
    rw [t,map_zsmul,mom_t] at e
    simpa using e
  exact ⟨k,by rw [t,u,one_smul]⟩

theorem card_bound (f : R) : (f.coeff.support.card : ℤ) ≤ (sq f).coeff 0 := by
  rw [sq,EdgePlane.norm_constant]
  calc
    _ = ∑ _ ∈ f.coeff.support, (1:ℤ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have := sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      omega

theorem binary_units (a : mom 0 f=1) (b : mom 0 g=1) (t : sq f+sq g=1+1) :
    (∃ i : ℤ, f=T i) ∧ (∃ j : ℤ, g=T j) := by
  have e := congrArg (fun p : R => p.coeff 0) t
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at e
  have z : (sq f).coeff 0 + (sq g).coeff 0 = 1+1 := by simpa using e
  have := card_pos a
  have := card_pos b
  have := card_bound f
  have := card_bound g
  exact ⟨single a (by omega),single b (by omega)⟩



theorem slope_ends : TurnDegrees.Ends Modes.slope 0 1 :=
  ends_one.add (ends_T (-1)) (by decide) (by decide)

theorem narrow_unit (e : mom 0 f=1) (t : width (Modes.slope*f) ≤ 1) :
    ∃ k : ℤ, f=T k := by
  obtain ⟨i,j,a,_⟩ := finite_ends (show f≠0 by intro h; simp [h] at e)
  rw [(measure (slope_ends.mul a)).2.1] at t
  have bound {g : R} {h k : ℤ} (p : Col.Peak g h) (m : k ∈ g.coeff.support) : k≤h := by
    apply WithBot.coe_le_coe.mp
    rw [← show g.degree = (h : WithBot ℤ) from p,ReflectionSupport.degree_eq]
    exact Finset.le_sup m
  have one (k : ℤ) (m : k ∈ f.coeff.support) : k=i := by
    have := bound a.hi m
    have := bound a.lo (k:=-k) (by simpa using m)
    omega
  apply single e
  exact Finset.card_le_one.mpr (fun k a l b => (one k a).trans (one l b).symm)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
