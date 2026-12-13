import Proofs.CompassPivotBalanced

/-! An isometry of the Laurent form has no nontrivial unipotent part at the identity. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open MatrixAnisotropyBridge NormalizedReflectionFrame LaurentPolynomial

theorem isotropic {A : M} (h : adj invert.toRingEquiv A * form * A = 0) : A = 0 := by
  apply Matrix.ext; intro i j
  have he := congrArg (fun Z : M => Z j j) h
  change ((adj invert.toRingEquiv A * form) * A) j j = 0 at he
  rw [Matrix.mul_apply] at he
  have hv : LaurentNorm.norm (A 0 j) (A 1 j) (A 2 j) = 0 := by
    simpa [LaurentNorm.norm,LaurentNorm.scalar,form,Matrix.mul_diagonal,
      Fin.sum_univ_three,MatrixAnisotropyBridge.adj,mul_comm,mul_left_comm,mul_assoc] using he
  obtain ⟨hx,hy,hz⟩ := LaurentNorm.anisotropic hv
  fin_cases i <;> simp [hx,hy,hz]

theorem fixed_orthogonal {G A : M} (hi : adj invert.toRingEquiv G * form * G = form)
    (ht : (G-1)*A = 0) : adj invert.toRingEquiv (G-1) * form * A = 0 := by
  rw [sub_mul,one_mul,sub_eq_zero] at ht
  have hh := congrArg (fun Z => Z * A) hi
  rw [mul_assoc,ht] at hh
  rw [adj_sub,adj_one,sub_mul,one_mul,sub_mul,hh,sub_self]

end
end Burau4.Compass.Pivot
