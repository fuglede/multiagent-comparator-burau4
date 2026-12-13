import Proofs.CompassMiddleEnergy

/-! The norm of the trinomial has only two unit-augmentation factors up to translation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {f : R}

theorem tri_ends : TurnDegrees.Ends tri 3 0 :=
  (ends_one.neg.add (ends_T 2) (by decide) (by decide)).add (ends_T 3) (by decide) (by decide)

theorem tri_top (i : ℤ) (u : i=2 ∨ i=3) : (sq tri).coeff i = -1 := by
  have t (k : ℤ) : (T k:R).coeff i=if k=i then 1 else 0 := Finsupp.single_apply
  rw [tri_expansion]
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply,t,← T_zero]
  rcases u with rfl|rfl <;> decide

theorem four_terms (e : TurnDegrees.Ends f 3 0) : f=
    f.coeff 0 • (T 0:R)+f.coeff 1 • (T 1:R)+f.coeff 2 • (T 2:R)+f.coeff 3 • (T 3:R) := by
  have a : Mark f 3 _ := ⟨(show Col.Peak f 3 from e.hi).cap,rfl⟩
  have b : Mark (invert f) 0 _ := ⟨(show Col.Peak (invert f) 0 from e.lo).cap,rfl⟩
  apply LaurentPolynomial.ext
  intro i
  have t (k : ℤ) : (T k:R).coeff i=if k=i then 1 else 0 := Finsupp.single_apply
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply,t]
  simp only [zsmul_eq_mul]
  by_cases z : i<0
  · have u : f.coeff i=0 := by simpa using b.above (-i) (by omega)
    rw [u]; split_ifs <;> omega
  by_cases w : 3 < i
  · rw [a.above i w]; split_ifs <;> omega
  have l : 0 ≤ i := by omega
  have r : i≤3 := by omega
  interval_cases i <;> simp

theorem tri_digits (e : TurnDegrees.Ends f 3 0) (t : sq f=sq tri) (m : mom 0 f=1) :
    (f.coeff 0= -1 ∧ f.coeff 1=0 ∧ f.coeff 2=1 ∧ f.coeff 3=1) ∨
    (f.coeff 0=1 ∧ f.coeff 1=1 ∧ f.coeff 2=0 ∧ f.coeff 3= -1) := by
  have a : Mark f 3 _ := ⟨(show Col.Peak f 3 from e.hi).cap,rfl⟩
  have b : Mark (invert f) 0 _ := ⟨(show Col.Peak (invert f) 0 from e.lo).cap,rfl⟩
  have n := tri_top 3 (.inr rfl)
  have w := tri_top 2 (.inl rfl)
  have g := (a.mul b).coeff
  rw [add_zero] at g
  rw [← t,sq,g,invert_apply,neg_zero] at n
  rw [← t,sq,coeff_mul_top a.above b.above 2 (by decide),invert_apply,invert_apply] at w
  norm_num only at w
  rw [four_terms e] at m
  simp only [map_add,map_zsmul,mom_t,pow_zero] at m
  simp only [zsmul_eq_mul,Int.cast_id,mul_one] at m
  have l := Int.eq_one_or_neg_one_of_mul_eq_one
    (show f.coeff 3 * (-f.coeff 0)=1 by rw [mul_neg,n]; decide)
  rcases l with h|h
  · rw [h,one_mul] at n
    rw [h,n] at w
    omega
  rw [h,neg_mul,one_mul,neg_inj] at n
  rw [h,n] at w
  omega


theorem tri_shapes (t : sq f=sq tri) (m : mom 0 f=1) :
    ∃ d : Bool, Translate f (model 3 tri d) := by
  obtain ⟨i,j,e,_⟩ := finite_ends (show f≠0 by intro z; simp [z] at m)
  have w : width f=3 := by rw [← high_sq,t,high_sq,(measure tri_ends).2.1,add_zero]
  rw [(measure e).2.1] at w
  have a : TurnDegrees.Ends (T j*f) 3 0 := by
    convert (ends_T j).mul e using 1 <;> omega
  have u := four_terms a
  rcases tri_digits a (by rw [sq_shift,t]) (by rw [(moments_mul _ _).1,mom_t,m]; simp) with
    ⟨h,i,k,l⟩|⟨h,i,k,l⟩
  · refine ⟨false,j,?_⟩
    rw [h,i,k,l] at u
    simpa only [zero_smul,add_zero,one_smul,neg_one_smul,T_zero,model,tri,ite_false,
      Bool.false_eq_true] using u
  refine ⟨true,j,?_⟩
  rw [h,i,k,l] at u
  rw [u]
  change _=reverse 3 tri
  simp only [zero_smul,add_zero,one_smul,neg_one_smul,T_zero,reverse,tri,
    map_add,map_neg,map_one,invert_T,mul_add,mul_neg,mul_one,← T_add]
  norm_num
  ring
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
