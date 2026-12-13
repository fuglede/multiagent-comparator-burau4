import Proofs.SingleEntry
import Proofs.IntegralUnitPlane

/-! Rigidity of the integral Laurent norm on the plane of a Burau edge. -/
namespace Burau4.EdgePlane

open LaurentPolynomial

/-- The orbit of the first axis meets the outer coordinate plane only in its
first and third coordinate lines. The nonzero coordinate is a signed Laurent
monomial. -/
theorem first_column_on_axis (w : Braid) (hm : (rho w).val 1 0 = 0) :
    ((rho w).val 2 0 = 0 ∧ ∃ k : ℤ,
      (rho w).val 0 0 = T k ∨ (rho w).val 0 0 = -T k) ∨
    ((rho w).val 0 0 = 0 ∧ ∃ k : ℤ,
      (rho w).val 2 0 = T k ∨ (rho w).val 2 0 = -T k) :=
  unit_two_axis _ _ (SingleEntry.first_column_norm_on_edge_plane w hm)

end Burau4.EdgePlane
