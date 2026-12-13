import Proofs.CompassPoleCycle

/-! Four non-axial residue classes in the first column of a crossing power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def normE (a : Eis) := Cusp.conj a*a

def shell (i : ℕ) (u v w : ℤ) :=
  normE ((b6^i) 0 0) = (u : Eis) ∧ normE ((b6^i) 1 0) = (v : Eis) ∧
  normE ((b6^i) 2 0) = (w : Eis)

theorem table : shell 2 4 0 3 ∧ shell 3 9 4 12 ∧ shell 4 4 9 12 ∧ shell 5 0 4 3 := by
  unfold shell
  decide +kernel

theorem formula (i k : ℤ) :
    Z (generator i k) 0 0 0 =
      normE (Z (crossGen^i) 0 0 0)*mult (-k) + normE (Z (crossGen^i) 0 1 0)*mult k -
      normE (Z (crossGen^i) 0 2 0) := by
  have he (j) : Z (axisGen^k * crossGen^i) 0 j 0 =
      atSix (diagonalStep k j j)*Z (crossGen^i) 0 j 0 := by
    simp [Z_entry,mult_zero,X_mul,axis_matrix,diagonalStep]
  rw [generator,mul_assoc,zpow_neg,plain_mul]
  have h := inner (crossGen^i) (axisGen^k * crossGen^i) 0 0
  simp only [neg_zero] at h ⊢
  rw [h,he,he,he]
  simp only [diagonalStep,Matrix.diagonal_apply_eq,mult,normE]
  simp
  ring

def radii (k u v w : ℤ) : Eis :=
  (u : Eis)*Cusp.conj ↑(ζ^k) + (v : Eis)*↑(ζ^k) - (w : Eis)

theorem profile {i k u v w : ℤ} {j : ℕ} (hj : i%6=j) (a : shell j u v w) :
    Z (generator i k) 0 0 0 = radii (k%6) u v w := by
  obtain ⟨p,q,r⟩ := a
  rw [formula,plain_periodic cross_period,hj,zpow_natCast,plain_pow,b6_eq,p,q,r,
    ← mult_star,mult_residue]
  rfl

theorem normZ (x : F2) (m : ℤ) : normE (Z x m 0 0) = normE (Z x 0 0 0) := by
  rw [normE,Z_entry,map_mul,mult_star,normE,Z_entry,mult_zero,one_mul]
  have h : mult (-m)*mult m=1 := by rw [← mult_add,neg_add_cancel,mult_zero]
  linear_combination Cusp.conj (atSix (X x 0 0)) * atSix (X x 0 0) * h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
