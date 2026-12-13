import Proofs.CompassEnergyZero

/-! The squared norm of the component complementary to the P line
is a scalar autocorrelation defect. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def dualRead (B : PM) := X*B 0 0 + X*B 1 0 + B 2 0

theorem reflected_read {A : PM} {n : ℕ} (hd : ∀ i j, (A i j).natDegree ≤ n) :
    dualRead (reflectM n A) = reflect (n+1) (read true A) := by
  have hz (i : Fin 3) : reflect (n+1) (A i 0) = X * reflect n (A i 0) := by
    simpa [reflect_one,add_comm 1] using
      reflect_mul (1 : ℤ[X]) _ (F := 1) (by simp) (hd i 0)
  have hx (i : Fin 3) : reflect (n+1) (X * A i 0) = reflect n (A i 0) := by
    simpa [add_comm 1] using reflect_mul X _ natDegree_X.le (hd i 0)
  simp [dualRead,read,reflectM,reflect_add,hz,hx]

theorem split_left (A B : PM) :
    energy (planePart * A) B =
    disc * energy A B - (1+X^2) * read true A * dualRead B := by
  rw [planePart,sub_mul,smul_mul_assoc,one_mul]
  simp [energy,disc,read,dualRead,projector,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  ring

theorem split_right (A B : PM) :
    energy A (reflectM 2 planePart * B) =
    disc * energy A B - (1+X^2) * read true A * dualRead B := by
  have hx : reflect 2 (X : ℤ[X]) = X := by
    simpa [revAt_le (by decide : 1 ≤ 2)] using (reflect_monomial (R := ℤ) 2 1)
  simp [energy,disc,read,dualRead,planePart,reflectM,projector,Matrix.one_apply,
    Matrix.mul_apply,Fin.sum_univ_three,reflect_neg,reflect_sub,reflect_add,reflect_one,hx,
    reflect_monomial,revAt_le]
  ring

theorem split_energy (A B : PM) :
    energy (planePart * A) (reflectM 2 planePart * B) =
    disc * (disc * energy A B - (1+X^2) * read true A * dualRead B) := by
  have he : read true (planePart * A) = 0 := by
    rw [planePart,sub_mul,smul_mul_assoc,one_mul]
    simp [read,disc,projector,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
    ring
  rw [split_right,he,mul_zero,zero_mul,sub_zero,split_left]


theorem prod_degree {A B : PM} {n k : ℕ} (h : ∀ i j, (A i j).natDegree ≤ n)
    (g : ∀ i j, (B i j).natDegree ≤ k) : ∀ i j, ((A*B) i j).natDegree ≤ n+k := by
  intro i j
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun t _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h i t) (g t j))

theorem vec_degree (d : Bool) (i j : Fin 3) : (vec d i j).natDegree ≤ 1 := by
  cases d <;> fin_cases i <;> fin_cases j <;> simp [vec]

theorem plane_degree (i j : Fin 3) : (planePart i j).natDegree ≤ 2 := by
  have hd : disc.natDegree ≤ 2 := by
    unfold disc
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (by simp)) (by simp))
  rw [planePart,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · by_cases h : i = j <;> simp [Matrix.one_apply,h,hd]
  · fin_cases i <;> fin_cases j <;> simp [projector]

theorem vec_energy (d : Bool) :
    energy (vec d) (reflectM 1 (vec d)) = (1+X^2) * disc := by
  rw [energy_read d _ _ (vec_degree d)]
  have he : read d (vec d) = disc := by cases d <;> simp [read,vec,disc] <;> ring
  have hx : reflect 2 (X : ℤ[X]) = X := by
    simpa [revAt_le (by decide : 1 ≤ 2)] using (reflect_monomial (R := ℤ) 2 1)
  rw [he,show 1+1 = (2 : ℕ) from rfl]
  congr 1
  simp [disc,reflect_add,reflect_sub,reflect_one,hx,reflect_monomial,revAt_le]
  ring

end
end Burau4.Compass.OpenSlot
