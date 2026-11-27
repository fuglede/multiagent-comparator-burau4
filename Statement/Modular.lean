import Statement
import Mathlib.Data.ZMod.Basic

namespace Burau4

open LaurentPolynomial

/-- Reduce every coefficient of an integral Laurent polynomial modulo `p`. -/
noncomputable def reduceCoefficients (p : ℕ) : R →+* LaurentPolynomial (ZMod p) :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))

/-- The challenge Burau representation with coefficients reduced modulo `p`. -/
noncomputable def rhoMod (p : ℕ) : Braid →* (Matrix (Fin 3) (Fin 3) (LaurentPolynomial (ZMod p)))ˣ :=
  (Matrix.GeneralLinearGroup.map (reduceCoefficients p)).comp rho

theorem rhoMod_val (p : ℕ) (b : Braid) :
    (rhoMod p b).val = (rho b).val.map (reduceCoefficients p) := rfl

@[simp] theorem reduceCoefficients_T (p : ℕ) (n : ℤ) :
    reduceCoefficients p (T n) = T n := by
  change AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

end Burau4
