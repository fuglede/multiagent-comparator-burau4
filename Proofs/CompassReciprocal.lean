import Proofs.CompassGapValue

/-! A polynomial pairing makes each reflected step adjoint to
the opposite step. This recovers the backwards entry directly by
reversing the coefficients of the forward entry. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def reflectM (n : ℕ) (B : PM) : PM := B.map (reflect n)

theorem reflectM_mul {A B : PM} {m n : ℕ} (ha : ∀ i j, (A i j).natDegree ≤ m)
    (hb : ∀ i j, (B i j).natDegree ≤ n) :
    reflectM (m+n) (A*B) = reflectM m A * reflectM n B := by
  apply Matrix.ext
  intro i j
  simp only [reflectM,Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_three,reflect_add,
    reflect_mul _ _ (ha _ _) (hb _ _)]

theorem reflectM_trace (n : ℕ) (B : PM) :
    (reflectM n B).trace = reflect n B.trace := by
  simp [reflectM,Matrix.trace,Fin.sum_univ_three,reflect_add]

def pairing : PM :=
  !![2*X^2,X^2+X^3,X+X^2; X+X^2,X+X^3,1+X; X^2+X^3,X^3+X^4,X+X^3]

theorem pairing_det : pairing.det ≠ 0 := by
  intro e
  have he := congrArg (eval (2 : ℤ)) e
  norm_num [pairing,Matrix.det_fin_three] at he

private theorem refX (n : ℕ) (hn : 1 ≤ n) : reflect n (X : ℤ[X]) = X ^ (n-1) := by
  simpa [revAt_le hn] using (reflect_monomial (R := ℤ) n 1)

theorem pairing_step (d : Bool) :
    pairing * reflectM 1 (step X d) = (step X (!d)).transpose * pairing := by
  apply Matrix.ext
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;>
    simp [pairing,reflectM,step,Matrix.mul_apply,Fin.sum_univ_three,
      reflect_sub,reflect_neg,reflect_one,refX 1 le_rfl] <;> ring

theorem pairing_proj :
    pairing * reflectM 2 projector = (-jump).transpose * pairing := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pairing,reflectM,projector,jump,Matrix.mul_apply,Fin.sum_univ_three,
      reflect_neg,reflect_one,refX 2 (by decide),reflect_monomial,revAt_le] <;> ring

end
end Burau4.Compass
