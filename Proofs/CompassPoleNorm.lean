import Proofs.CompassPoleBare

/-! A product test at inverse sixth roots modulo seven. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem eval_bar (u : K7ˣ) (f : R) : atRoot u (invert f) = atRoot u⁻¹ f := by
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : LaurentPolynomial.C a = (a : R) := by simp
    simp [hc]
  | h_add h g => rw [map_add,map_add,map_add,h,g]
  | h_C_mul_T n a ih =>
    rw [T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    simp [atRoot,eval₂_T]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    simp [atRoot,eval₂_T]

theorem norm7 {x : F2} (h : accepts (vec x)) :
    (column7 root x).1 * (column7 root⁻¹ x).1 = 1 := by
  have hs : atRoot root (1+Sides.S) = 0 := by
    simp only [atRoot,Sides.S,map_add,map_one,map_neg,eval₂_T,zpow_one,zpow_neg_one]
    decide
  obtain ⟨g,e⟩ := norm_factor ((accepts_iff _).mp h)
  rw [balance_vec,sq] at e
  have he := congrArg (atRoot root) e
  rw [map_sub,map_one,map_mul,eval_bar,map_mul,hs,zero_mul,sub_eq_zero] at he
  exact he.symm

def trip7 (u : K7ˣ) (i k j l r m : ℤ) : K7 :=
  (run7 u (-i) (diag7 u k (run7 u (i-j)
    (diag7 u l (run7 u (j-r) (diag7 u m (run7 u r (1,0,0)))))))).1

theorem trip7_eq {u : K7ˣ} (hu : Sixth u) (i k j l r m : ℤ) :
    (column7 u (triple i k j l r m)).1 = trip7 u i k j l r m := by
  have h0 : column7 u 1 = (1,0,0) := by simp [column7,X_one]
  simp only [triple,generator,mul_assoc]
  rw [← mul_assoc (crossGen^i),← zpow_add,← sub_eq_add_neg,← mul_assoc (crossGen^j),
    ← zpow_add,← sub_eq_add_neg,run7_col hu,diag7_col,run7_col hu,diag7_col,run7_col hu,
    diag7_col,← mul_one (crossGen^r),run7_col hu,h0]
  rfl

def tripleNorm (i k j l r m : ℤ) :=
  trip7 root i k j l r m * trip7 root⁻¹ i k j l r m

theorem triple_test {i k j l r m : ℤ} (h : accepts (vec (triple i k j l r m))) :
    tripleNorm i k j l r m = 1 := by
  have e := norm7 h
  rw [trip7_eq (by unfold Sixth; decide : Sixth root),
    trip7_eq (by unfold Sixth; decide : Sixth root⁻¹)] at e
  exact e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
