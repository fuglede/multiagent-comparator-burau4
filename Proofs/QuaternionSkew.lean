import Proofs.QuaternionBracket

/-! Compactness at the leading coefficient. A nonzero bracket of
skew-Hermitian matrices cannot commute with either input. -/
namespace Burau4.QuaternionCover
open Matrix MatrixAnisotropyBridge
noncomputable section

def conjugation : Gaussian ≃+* Gaussian where
  toFun := bar
  invFun := bar
  left_inv x := by ext <;> simp [bar]
  right_inv x := by ext <;> simp [bar]
  map_add' x y := by ext <;> simp [bar,add_comm]
  map_mul' x y := by ext <;> simp [bar]; ring

def Skew (X : Mat) : Prop := adj conjugation X = -X

theorem skew_direction (v : V) : Skew (direction v) := by
  apply Matrix.ext
  intro i j
  have hc : ∀ x, conjugation x = bar x := fun _ => rfl
  fin_cases i <;> fin_cases j <;> simp [adj,direction,hc,bar] <;> rfl

private def realPart : Gaussian →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem norm_sq (z : Gaussian) :
    realPart (conjugation z * z) = z.re^2 + z.im^2 := by
  change (bar z * z).re = _
  simp [bar]
  ring

theorem positive {X : Mat} (h : trace (adj conjugation X * X) = 0) : X = 0 := by
  have e := congrArg realPart h
  simp only [trace,diag_apply,Matrix.mul_apply,adj,transpose_apply,map_apply,
    map_sum,norm_sq,map_zero] at e
  have hn (i j : Fin 3) : 0 ≤ (X j i).re^2 + (X j i).im^2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))).mp e
  apply Matrix.ext
  intro i j
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn j k)).mp
    (he j (Finset.mem_univ _)) i (Finset.mem_univ _)
  change X i j = 0
  ext <;> simp only [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] <;>
    nlinarith [sq_nonneg (X i j).re,sq_nonneg (X i j).im]

variable {A B : Mat}

theorem Skew.comm (hA : Skew A) (hB : Skew B) : Skew (bracket A B) := by
  unfold Skew at *
  rw [bracket,adj_sub,adj_mul,adj_mul,hA,hB,neg_mul_neg,neg_mul_neg,neg_sub]

theorem bracket_flip (A B : Mat) : bracket B A = -bracket A B := by
  rw [bracket,bracket,neg_sub]

theorem Skew.repeat_right (hA : Skew A) (hB : Skew B) (h : bracket A B ≠ 0) :
    bracket (bracket A B) B ≠ 0 := by
  intro he
  let C := bracket A B
  have hc : C * B = B * C := sub_eq_zero.mp he
  have htr : trace (C * C) = 0 := by
    change trace ((A*B-B*A)*C) = 0
    rw [sub_mul,trace_sub,trace_mul_cycle B A C,hc,trace_mul_cycle B C A,sub_self]
  apply h
  apply positive
  have hh : adj conjugation C = -C := hA.comm hB
  change trace (adj conjugation C * C) = 0
  rw [hh,neg_mul,trace_neg,htr,neg_zero]

end
end Burau4.QuaternionCover
