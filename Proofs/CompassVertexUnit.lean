import Proofs.CompassVertexIntersection

/-! A Laurent unit with value one is determined by its first derivative. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

private theorem upper {x : R} {i j : ℤ} (h : x.degree = (i : WithBot ℤ))
    (hm : j ∈ x.coeff.support) : j ≤ i := by
  apply WithBot.coe_le_coe.mp
  rw [← h,ReflectionSupport.degree_eq]
  exact Finset.le_sup hm

theorem unit_formula {x : R} (h : x ∣ 1) (e : mom 0 x = 1) : x = T (mom 1 x) := by
  obtain ⟨i,j,a,ha⟩ := finite_ends (show x ≠ 0 by intro hz; simp [hz] at e)
  have he := ends_one.order_bound (k := 1) a (by rwa [pow_one])
  have hs : ∀ k ∈ x.coeff.support, k = i := by
    intro k hk
    have hu := upper a.hi hk
    have hl := upper (j := -k) a.lo (by simpa using hk)
    omega
  have hx : x = AddMonoidAlgebra.single i (x.coeff i) := by
    apply LaurentPolynomial.ext
    intro k
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases h : k=i
    · simp [h]
    · rw [ite_eq_right (Ne.symm h)]
      exact Finsupp.notMem_support_iff.mp (fun hk => h (hs _ hk))
  rw [single_eq_C_mul_T] at hx
  have hu : x = x.coeff i • (T i : R) := by
    simpa [zsmul_eq_mul] using hx
  have hh : x.coeff i = 1 := by
    rw [hu,map_zsmul,mom_t] at e
    simpa using e
  rw [hu,hh,one_smul,mom_t,pow_one]

end
end Burau4.Compass.Signal.Band.Spectrum
