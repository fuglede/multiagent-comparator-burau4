import Proofs.CompassPoleCross

/-! Even crossing powers have additive first derivatives and additive lower left second entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def firstM (n d : ℤ) : Mat :=
  !![0,0,-2*n;0,0,2*(n+d);-n,n+d,0]

structure EvenJet (x : F2) (n : ℤ) : Prop where
  base : valueN x = 1
  low : linear x = firstM n 0
  last : quad x 2 0 = -n

theorem neutral : EvenJet 1 0 := by
  constructor
  · ext i j; simp [valueN,X_one,Matrix.one_apply,apply_ite (alt 0),alt_one]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [linear,X_one,firstM,alt_one]
  · simp [quad,X_one]

theorem square : EvenJet (crossGen^2) 1 := by
  obtain ⟨a,b,c⟩ := cross_tables
  rw [pow_two]
  constructor
  · rw [value_mulN,a]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [linear_mul,a,b]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [quad_mul,a,b,c,two_smul]
    decide

theorem EvenJet.mul {x y : F2} {m n : ℤ} (a : EvenJet x m) (b : EvenJet y n) :
    EvenJet (x*y) (m+n) := by
  constructor
  · rw [value_mulN,a.base,b.base,mul_one]
  · rw [linear_mul,a.base,b.base,one_mul,mul_one,a.low,b.low]
    ext i j; fin_cases i <;> fin_cases j <;> simp [firstM] <;> ring
  · rw [quad_mul,a.base,b.base,one_mul,mul_one,a.low,b.low,two_smul]
    simp [firstM,a.last,b.last]
    omega

theorem EvenJet.inv {x : F2} {m : ℤ} (a : EvenJet x m) : EvenJet x⁻¹ (-m) := by
  have v := value_mulN x x⁻¹
  rw [mul_inv_cancel,neutral.base,a.base,one_mul] at v
  have l := linear_mul x x⁻¹
  rw [mul_inv_cancel,neutral.low,a.base,← v,a.low,one_mul,mul_one] at l
  have he : linear x⁻¹ = firstM (-m) 0 := by
    rw [eq_sub_iff_add_eq'.mpr l.symm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [firstM]
  refine ⟨v.symm,he,?_⟩
  have q := quad_mul x x⁻¹
  rw [mul_inv_cancel,a.base,← v,one_mul,mul_one,a.low,he,two_smul] at q
  have h := congrArg (fun A : Mat => A 2 0) q
  simp [neutral.last,a.last,firstM] at h
  omega

theorem even_jet (n : ℤ) : EvenJet (crossGen^(2*n)) n := by
  induction n using Int.induction_on with
  | zero => simpa using neutral
  | succ n ih =>
    rw [mul_add,mul_one,zpow_add,zpow_ofNat]
    exact ih.mul square
  | pred n ih =>
    rw [mul_sub,mul_one,sub_eq_add_neg,zpow_add,zpow_neg,zpow_ofNat]
    exact ih.mul square.inv

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
