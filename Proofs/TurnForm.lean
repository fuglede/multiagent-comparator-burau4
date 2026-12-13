import Proofs.TurnDominance

/-! A necessary product identity for two sides separated by a
plane. It only uses the two diagonal entries of the plane and
its inverse, and two coordinates of each first column. -/
namespace Burau4.TurnCollection.Sides
open LaurentPolynomial TurnDegrees Interior NormalizedReflectionFrame
noncomputable section

private theorem swap_mem : swap ∈ isometries := by
  simpa [odd] using odd_isometry 1

private theorem folded_mem (w : FreeGroup Bool) : folded w ∈ isometries := by
  have hh := isometries.mul_mem (odd_isometry w) swap_mem
  simpa [odd,mul_assoc,swap_square] using hh

private theorem atoms_mem (l : List ℤ) : (l.map atom).prod ∈ isometries := by
  have ha : A ∈ isometries := folded_mem _
  have he : E ∈ isometries := isometries.mul_mem swap_mem (folded_mem _)
  induction l with
  | nil => exact isometries.one_mem
  | cons i l ih =>
    exact isometries.mul_mem (isometries.mul_mem (isometries.mul_mem
      (isometries.zpow_mem ha i) he) (isometries.zpow_mem ha (-i))) ih

private theorem path_mem (l : List (List ℤ)) : matrixPath l ∈ isometries := by
  induction l with
  | nil => exact isometries.one_mem
  | cons w l ih => exact isometries.mul_mem (isometries.mul_mem (atoms_mem w) swap_mem) ih

private theorem bar_twist (f : R) : twist (invert f) = invert (twist f) := by
  have ht : twist (T 1) = -T 1 := by rw [twist,eval₂_T,zpow_one]; rfl
  have hu : twist (T (-1)) = -T (-1) := by rw [twist,eval₂_T,zpow_neg_one]; rfl
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : C a = (a : R) := by simp
    simp [hc]
  | h_add h g => rw [map_add,map_add,map_add,map_add,h,g]
  | h_C_mul_T n a ih =>
    rw [T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    simp [ht,hu]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    simp [ht,hu]

private theorem form_column (p : List (List ℤ)) :
    col p 0 * invert (col p 0) + col p 1 * invert (col p 1) +
      twist LaurentNorm.s * col p 2 * invert (col p 2) = 1 := by
  have h := path_mem p
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (matrixPath p).val *
    form * (matrixPath p).val = form at h
  have e := congrArg (fun Z : M => Z 0 0) h
  simp [form,MatrixAnisotropyBridge.adj,Matrix.mul_apply,Fin.sum_univ_three] at e
  have g := congrArg twist e
  simp only [map_add,map_mul,map_one,bar_twist] at g
  unfold col
  linear_combination g

private theorem row_plane (l : List ℤ) (hn : l ≠ []) (hc : l.IsChain (· ≠ ·)) :
    let U := (l.map atom).prod
    let D := twist (U.val 1 1)
    let D' := twist (U⁻¹.val 1 1)
    let B := twist (U.val 1 2)
    D' = invert D ∧ B * invert B = twist LaurentNorm.s * (1-D*D') := by
  let U := (l.map atom).prod
  have h := atoms_mem l
  let A := MatrixAnisotropyBridge.adj invert.toRingEquiv U.val
  change A * form * U.val = form at h
  have he : A * form = form * U⁻¹.val := by
    calc
      _ = (A * form * U.val) * U⁻¹.val := by rw [mul_assoc,Units.mul_inv,mul_one]
      _ = _ := by rw [h]
  have h₁ := congrArg (fun Z : M => Z 1 1) he
  have h₂ := congrArg (fun Z : M => Z 2 1) he

  have hz : U.val 1 0 = 0 := by
    have := (data_at l hn hc).1.shape
    exact congrArg (fun Z : M => Z 1 0) this
  have h₃ := congrArg (fun Z : M => Z 1 1) (Units.mul_inv U)
  dsimp only
  change twist (U⁻¹.val 1 1) = _ ∧ _ = _ * (1 - _ * twist (U⁻¹.val 1 1))
  generalize U⁻¹.val = V at h₁ h₂ h₃ ⊢
  simp [A,form,MatrixAnisotropyBridge.adj] at h₁ h₂
  simp [Matrix.mul_apply,Fin.sum_univ_three,hz] at h₃
  have e : U.val 1 2 * invert (U.val 1 2) =
      LaurentNorm.s * (1-U.val 1 1 * V 1 1) := by
    rw [h₂]
    linear_combination LaurentNorm.s * h₃
  have f := congrArg twist e
  have g := congrArg twist h₁.symm
  simp only [map_mul,map_sub,map_one,bar_twist] at f g
  exact ⟨g,f⟩

private theorem residual {D E B x y z u s : R}
    (hD : E = invert D) (hB : B * invert B = s * (1-D*E))
    (h : x * invert x + y * invert y + s * z * invert z = 1)
    (hu : u = D*x + B*z) :
    let n := 1 - y * invert y
    (D*n - u*invert x) * (E*n - x*invert u) =
      (n-x*invert x)*(n-u*invert u) := by
  let n := 1 - y * invert y
  have hn : n - x*invert x = s * z * invert z := by
    unfold n
    linear_combination -h
  have hx : (u-D*x)*(invert u - E*invert x) = (1-D*E)*(n-x*invert x) := by
    rw [hu,map_add,map_mul,map_mul,← hD,add_sub_cancel_left,add_sub_cancel_left,hn]
    linear_combination z*invert z*hB
  change (D*n - _)*(E*n - _) = (n-_)*(n-_)
  linear_combination n*hx

theorem product_identity {p q : List (List ℤ)} {l : List ℤ}
    (hn : l ≠ []) (hc : l.IsChain (· ≠ ·))
    (he : col (l::p) 1 = col q 0) :
    let U := (l.map atom).prod
    let D := twist (U.val 1 1)
    let E := twist (U⁻¹.val 1 1)
    let n := 1 - col p 1 * invert (col p 1)
    (D*n - col q 0*invert (col p 0)) * (E*n - col p 0*invert (col q 0)) =
      (n-col p 0*invert (col p 0))*(n-col q 0*invert (col q 0)) := by
  let U := (l.map atom).prod
  have h₀ : U.val 1 0 = 0 := congrArg (fun Z : M => Z 1 0) (data_at l hn hc).1.shape
  have hp : matrixPath (l::p) = U * (swap * matrixPath p) := mul_assoc _ _ _
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  have hu : col q 0 = twist (U.val 1 1) * col p 0 + twist (U.val 1 2) * col p 2 := by
    rw [← he]
    simp [col,hp,Units.val_mul,hs,Matrix.mul_apply,Fin.sum_univ_three,h₀,Matrix.vecMul,Matrix.vecHead,Matrix.vecTail]
  obtain ⟨hD,hB⟩ := row_plane l hn hc
  exact residual hD hB (form_column p) hu

end
end Burau4.TurnCollection.Sides
