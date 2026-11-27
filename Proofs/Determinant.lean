import Statement

/-! The determinant restricts the possible kernel to braids with zero exponent sum. -/
namespace Burau4

/-- Signed Artin exponent sum, with the additive integers written multiplicatively. -/
def exponentSum : Braid →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd 1) rfl rfl rfl

@[simp] theorem exponentSum_sigma (g : Gen) :
    exponentSum (sigma g) = Multiplicative.ofAdd 1 := by simp [exponentSum]

/-- The Laurent monomial indexed by an integer, as a unit. -/
noncomputable def monomial : Multiplicative ℤ →* Rˣ where
  toFun n := (LaurentPolynomial.isUnit_T (R := ℤ) n.toAdd).unit
  map_one' := Units.ext LaurentPolynomial.T_zero
  map_mul' x y := Units.ext (LaurentPolynomial.T_add x.toAdd y.toAdd)

theorem monomial_injective : Function.Injective monomial := by
  intro i j h
  have hd := congrArg (fun p : Rˣ => LaurentPolynomial.degree (p.val)) h
  change LaurentPolynomial.degree (LaurentPolynomial.T i.toAdd : R) =
    LaurentPolynomial.degree (LaurentPolynomial.T j.toAdd : R) at hd
  simpa using hd

/-- Squaring removes the sign from the generator determinant `-t`. -/
theorem det_squared (b : Braid) :
    (Matrix.GeneralLinearGroup.det (rho b))^2 = monomial (exponentSum b)^2 := by
  have eqn :
      (Matrix.GeneralLinearGroup.det.comp rho)^2 = (monomial.comp exponentSum)^2 := by
    apply hom_ext
    intro g
    apply Units.ext
    change ((rho (sigma g)).val.det)^2 = _
    simp only [rho_sigma, genMatrix_det, even_two.neg_pow]
    change t^2 = ((LaurentPolynomial.T (exponentSum (sigma g)).toAdd : R))^2
    simp [exponentSum, t]
  exact DFunLike.congr_fun eqn b

/-- Every braid acting trivially has signed exponent sum zero. -/
theorem exponentSum_eq_zero_of_rho_eq_one {b : Braid} (hb : rho b = 1) :
    (exponentSum b).toAdd = 0 := by
  have h := det_squared b
  rw [hb, map_one, one_pow, ← map_pow, ← monomial.map_one] at h
  have hh := congrArg Multiplicative.toAdd (monomial_injective h)
  simpa using hh

theorem exponentSum_eq_one_of_rho_eq_one {b : Braid} (hb : rho b = 1) :
    exponentSum b = 1 := exponentSum_eq_zero_of_rho_eq_one hb

end Burau4
