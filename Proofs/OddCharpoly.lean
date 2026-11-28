import Statement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NoncommRing

/-! Characteristic polynomial identities for invertible three-by-three matrices of
negative determinant one. -/

namespace Burau4.OddCharpoly

open Matrix Polynomial
open scoped Ring

variable {K : Type*} [CommRing K]

/-- In dimension three, determinant minus one cancels the sign in the
reciprocal characteristic polynomial formula. -/
theorem charpoly_eq_reverse_inv (G : (Matrix (Fin 3) (Fin 3) K)ˣ)
    (hdet : G.val.det = -1) : G.val.charpoly = G⁻¹.val.charpolyRev := by
  have hdetInv : G⁻¹.val.det = -1 := by
    have h := congrArg Matrix.det G.mul_inv
    rw [Matrix.det_mul, hdet, Matrix.det_one, neg_one_mul, neg_eq_iff_eq_neg] at h
    exact h
  have hinv : (-1 : K)⁻¹ʳ = -1 := by
    simpa using Ring.inverse_unit (-1 : Kˣ)
  have h := Matrix.charpoly_inv G⁻¹.val G⁻¹.isUnit
  rw [← Matrix.coe_units_inv G⁻¹, inv_inv, hdetInv, hinv] at h
  simpa [pow_succ] using h

variable [Nontrivial K]

/-- The linear coefficient is the negative trace of the inverse, while the
quadratic coefficient is the negative trace of the original matrix. -/
theorem charpoly_of_det_neg_one (G : (Matrix (Fin 3) (Fin 3) K)ˣ)
    (hdet : G.val.det = -1) :
    G.val.charpoly = X ^ 3 - C G.val.trace * X ^ 2 - C G⁻¹.val.trace * X + 1 := by
  have hd : G.val.charpoly.coeff 0 = 1 := by
    simpa [hdet, pow_succ] using (Matrix.det_eq_sign_charpoly_coeff G.val).symm
  have ht : G.val.charpoly.coeff 2 = -G.val.trace := by
    have h := congrArg Neg.neg (Matrix.trace_eq_neg_charpoly_coeff G.val)
    simpa using h.symm
  have htInv : G.val.charpoly.coeff 1 = -G⁻¹.val.trace := by
    rw [charpoly_eq_reverse_inv G hdet, Matrix.coeff_charpolyRev_eq_neg_trace]
  have hm : G.val.charpoly.coeff 3 = 1 := by
    simpa [leadingCoeff, Matrix.charpoly_natDegree_eq_dim] using G.val.charpoly_monic.leadingCoeff
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro n
  rcases n with _ | _ | _ | _ | n
  · simpa [coeff_X_pow, coeff_C_mul, coeff_X, AddMonoidAlgebra.one_def] using hd
  · simpa [coeff_X_pow, coeff_C_mul, coeff_X, AddMonoidAlgebra.one_def] using htInv
  · simpa [coeff_X_pow, coeff_C_mul, coeff_X, AddMonoidAlgebra.one_def] using ht
  · simpa [coeff_X_pow, coeff_C_mul, coeff_X, AddMonoidAlgebra.one_def] using hm
  · have hz : G.val.charpoly.coeff (n + 4) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp [Matrix.charpoly_natDegree_eq_dim]
    simpa [coeff_X_pow, coeff_C_mul, coeff_X, AddMonoidAlgebra.one_def] using hz


/-- The characteristic polynomial of a matrix with both traces one gives a
square-zero error term for its square. -/
theorem sq_sub_one_sq_eq_zero (G : (Matrix (Fin 3) (Fin 3) K)ˣ)
    (hdet : G.val.det = -1) (htrace : G.val.trace = 1)
    (htraceInv : G⁻¹.val.trace = 1) : (G.val ^ 2 - 1) ^ 2 = 0 := by
  have h := Matrix.aeval_self_charpoly G.val
  rw [charpoly_of_det_neg_one G hdet, htrace, htraceInv] at h
  simp only [map_one, one_mul, map_add, map_sub, map_pow, Polynomial.aeval_X] at h
  calc
    _ = (G.val ^ 3 - G.val ^ 2 - G.val + 1) * (G.val + 1) := by noncomm_ring
    _ = _ := by rw [h, zero_mul]

/-- A determinant-minus-one involution other than minus the identity has
trace one over a domain. -/
theorem trace_one_of_sq_eq_one {K : Type*} [CommRing K] [IsDomain K]
    (G : (Matrix (Fin 3) (Fin 3) K)ˣ) (hdet : G.val.det = -1)
    (hsquare : G.val ^ 2 = 1) (hne : G.val ≠ -1) : G.val.trace = 1 := by
  have hmul : G.val * G.val = 1 := by simpa [pow_two] using hsquare
  have hinv : G⁻¹.val = G.val := by
    calc
      _ = G⁻¹.val * (G.val * G.val) := by rw [hmul, mul_one]
      _ = _ := by rw [← mul_assoc, G.inv_mul, one_mul]
  have hc := Matrix.aeval_self_charpoly G.val
  rw [charpoly_of_det_neg_one G hdet, hinv] at hc
  simp only [map_add, map_sub, map_pow, map_one, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C] at hc
  have hcube : G.val ^ 3 = G.val := by rw [pow_succ, hsquare, one_mul]
  rw [hcube, hsquare, mul_one] at hc
  have hsmul : (1 - G.val.trace) • (G.val + 1) = 0 := by
    rw [Algebra.smul_def, map_sub, map_one]
    calc
      _ = G.val - algebraMap K (Matrix (Fin 3) (Fin 3) K) G.val.trace -
          algebraMap K (Matrix (Fin 3) (Fin 3) K) G.val.trace * G.val + 1 := by
        noncomm_ring
      _ = _ := hc
  by_contra htrace
  have hzero : G.val + 1 = 0 := by
    ext i j
    have hi := congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A i j) hsmul
    change (1 - G.val.trace) * (G.val + 1) i j = 0 at hi
    exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (Ne.symm htrace))
  apply hne
  calc
    G.val = (G.val + 1) - 1 := by simp
    _ = -1 := by rw [hzero, zero_sub]

end Burau4.OddCharpoly
