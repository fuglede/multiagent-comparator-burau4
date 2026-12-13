import Proofs.CompassMiddleBinary

/-! Normalize a width-four scalar to five consecutive coefficients. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {f : R}

structure Window (f : R) : Prop where
  low : f.coeff 0≠0
  top : f.coeff 4≠0
  outside : ∀ i : ℤ, i<0 ∨ 4 < i → f.coeff i=0

theorem window_of_ends (e : TurnDegrees.Ends f 4 0) : Window f := by
  refine ⟨?_,coeff_ne e.hi,?_⟩
  · simpa only [invert_apply,neg_zero] using coeff_ne e.lo
  intro i h
  rcases h with t|t
  · have u : Mark (invert f) 0 _ := ⟨(show Col.Peak (invert f) 0 from e.lo).cap,rfl⟩
    simpa only [invert_apply,neg_neg] using u.above (-i) (by omega)
  have u : Mark f 4 _ := ⟨(show Col.Peak f 4 from e.hi).cap,rfl⟩
  exact u.above i t

theorem window_of_width (h : width f=4) : ∃ k : ℤ, Window (T k*f) := by
  obtain ⟨i,j,e,_⟩ := finite_ends (show f≠0 by intro z; simp [z,width,high] at h)
  rw [(measure e).2.1] at h
  refine ⟨j,window_of_ends ?_⟩
  convert (ends_T j).mul e using 1 <;> omega

theorem Window.eq (e : Window f) :
    f=f.coeff 0 • (T 0:R)+f.coeff 1 • (T 1:R)+f.coeff 2 • (T 2:R)+
      f.coeff 3 • (T 3:R)+f.coeff 4 • (T 4:R) := by
  apply LaurentPolynomial.ext
  intro i
  have t (k : ℤ) : (T k:R).coeff i=if k=i then 1 else 0 := Finsupp.single_apply
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply,t]
  simp only [zsmul_eq_mul]
  by_cases a : i<0 ∨ 4 < i
  · rw [e.outside _ a]
    split_ifs <;> omega
  have l : 0 ≤ i := by omega
  have t : i≤4 := by omega
  interval_cases i <;> simp

theorem shifted_bins (x : F2) (k r : ℤ) : bin r (T k * observable x) =
    (if k%4=r then 1 else 0)+(if (k-1)%4=r then 1 else 0) := by
  obtain ⟨g,u⟩ := observable_period x
  have e : T k*observable x = period*(T k*g)+(T k+T (k-1)) := by
    rw [mul_left_comm period, ← u, Modes.slope,sub_eq_add_neg k,T_add,mul_sub,mul_add,mul_one,
      sub_add_cancel]
  rw [e,map_add,bin_period,zero_add,map_add,bin_T,bin_T]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
