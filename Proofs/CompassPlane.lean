import Proofs.CompassColumn
import Proofs.IntegralUnitPlane

/-! A zero corner puts the transported negative axis in the plane.
Self-adjointness fixes the complementary column as well as the row. -/
namespace Burau4.Compass
open LaurentPolynomial NormalizedReflectionFrame
noncomputable section

variable {l : List Bool}

theorem plane_row (h : pencil l 0 0 = 0) (j : Fin 3) :
    (mirror l).val 2 j = (1 : M) 2 j := by
  have hh := congrArg (fun Z : M => Z 2 0) (column_ray l)
  have hn := pow_ne_zero (asc (some true) l) (left_ne_zero_of_mul_eq_one uz)
  simp [frame,Matrix.mul_apply,Fin.sum_univ_three,embedCol,column,h,hn] at hh
  obtain ⟨D,hD⟩ := outer_ray l
  have he := congrArg (fun Z : M => Z 2 j) hD
  have hr (k : Fin 3) (hk : k ≠ 0) : ray l 2 k = 0 := by
    fin_cases k <;> first | contradiction | simp [ray,axisM,pick,Matrix.mul_apply,Fin.sum_univ_three]
  simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_three,hr 1 (by decide),
    hr 2 (by decide),hh,zero_mul,add_zero,sub_eq_zero] at he
  exact he.symm

private theorem self_adjoint (l : List Bool) :
    MatrixAnisotropyBridge.adj invert.toRingEquiv (mirror l).val * form =
      form * (mirror l).val := by
  have he := mirror_iso l
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (mirror l).val * form * (mirror l).val =
    form at he
  conv_rhs => rw [← he,mul_assoc _ (mirror l).val,← pow_two,mirror_sq,mul_one]

theorem plane_column (h : pencil l 0 0 = 0) :
    (mirror l).val 0 2 = 0 ∧ (mirror l).val 1 2 = 0 := by
  constructor
  · have he := congrArg (fun Z : M => Z 0 2) (self_adjoint l)
    simpa [form,MatrixAnisotropyBridge.adj,plane_row h] using he.symm
  · have he := congrArg (fun Z : M => Z 1 2) (self_adjoint l)
    simpa [form,MatrixAnisotropyBridge.adj,plane_row h] using he.symm


theorem plane_cases (h : pencil l 0 0 = 0) :
    ((mirror l).val 1 0 = 0 ∧ (mirror l).val 0 1 = 0) ∨
    ((mirror l).val 0 0 = 0 ∧ (mirror l).val 1 1 = 0) := by
  have he := mirror_iso l
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (mirror l).val * form * (mirror l).val =
    form at he
  have ht := congrArg (fun Z : M => Z 0 0) he
  have hn : (mirror l).val 0 0 * invert ((mirror l).val 0 0) +
      (mirror l).val 1 0 * invert ((mirror l).val 1 0) = 1 := by
    simpa [form,MatrixAnisotropyBridge.adj,Matrix.mul_apply,Fin.sum_univ_three,plane_row h,
      mul_comm] using ht
  have hb := congrArg (fun Z : M => Z 0 1) (self_adjoint l)
  simp [form,MatrixAnisotropyBridge.adj] at hb
  rcases EdgePlane.unit_two_axis _ _ hn with ⟨hc,_⟩|⟨hc,_⟩
  · exact Or.inl ⟨hc,by simpa [hc] using hb.symm⟩
  · right
    have hu : (mirror l).val 1 0 ≠ 0 := by intro e; simp [e,hc] at hn
    have hv := mirror_sq l
    rw [pow_two] at hv
    have hd := congrArg (fun Z : M => Z 1 0) hv
    simp [Matrix.mul_apply,Fin.sum_univ_three,hc,plane_row h,hu] at hd
    exact ⟨hc,hd⟩

end
end Burau4.Compass
