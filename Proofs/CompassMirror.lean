import Proofs.CompassAxis

/-! A pair of transported reflections with the same projective
axis have a square-zero difference. -/
namespace Burau4.Compass
open ReflectionWords NormalizedReflectionFrame
noncomputable section

def transport (l : List Bool) := eval (route (some true) l)
def target (l : List Bool) := finish (some true) l
def mirror (l : List Bool) := transport l * reflection (target l) * (transport l)⁻¹
def ray (l : List Bool) := (transport l).val * axisM (target l)

theorem neg_ray (l : List Bool) : (1 + (mirror l).val) * ray l = 0 := by
  rw [mirror,ray,Units.val_mul,Units.val_mul,add_mul,one_mul,
    ← mul_assoc (_ * _ * _),mul_assoc _ (transport l)⁻¹.val,Units.inv_mul,mul_one,
    mul_assoc,← mul_add,← one_mul (axisM _),← mul_assoc (reflection _).val,mul_one,
    ← add_mul,axisM_neg,mul_zero]

theorem outer_ray (l : List Bool) : ∃ D, 1 - (mirror l).val = ray l * D := by
  have he := axisM_outer (target l)
  refine ⟨dual (target l) * (transport l)⁻¹.val,?_⟩
  rw [mirror,ray,Units.val_mul,Units.val_mul,← mul_assoc,mul_assoc (transport l).val (axisM _),
    ← he,mul_sub,mul_one,sub_mul,Units.mul_inv]

theorem mirror_iso (l : List Bool) : mirror l ∈ isometries := by
  have hp (i : Color) : reflection i ∈ isometries := odd_isometry _
  have hx : transport l ∈ isometries := by
    unfold transport ReflectionWords.eval
    induction route (some true) l with
    | nil => exact isometries.one_mem
    | cons i l ih => exact isometries.mul_mem (hp i) ih
  exact isometries.mul_mem (isometries.mul_mem hx (hp _)) (isometries.inv_mem hx)

theorem mirror_sq (l : List Bool) : (mirror l).val ^ 2 = 1 := by
  have he : mirror l ^ 2 = 1 := by rw [mirror,conj_pow,reflection_square]; simp
  rw [← Units.val_pow_eq_pow_val,he,Units.val_one]


private theorem cross {l r : List Bool} {a b : R} (ha : a ≠ 0)
    (h : a • ray r = b • ray l) : (1+(mirror l).val) * (1-(mirror r).val) = 0 := by
  obtain ⟨D,hD⟩ := outer_ray r
  apply smul_right_injective M ha
  dsimp only
  rw [hD,← mul_assoc,← smul_mul_assoc,← mul_smul_comm,h,mul_smul_comm,
    neg_ray,smul_zero,zero_mul,smul_zero]

private theorem diff_sq {A B : M} (hA : A^2 = 1) (hB : B^2 = 1)
    (h : (1+A)*(1-B) = 0) (g : (1+B)*(1-A) = 0) : (A*B-1)^2 = 0 := by
  rw [mul_sub,mul_one,add_mul,one_mul,sub_eq_zero] at h g
  have he : A*B-1 = A-B := by
    calc
      _ = (B+A*B) - 1 - B := by abel
      _ = _ := by rw [← h]; abel
  rw [he,pow_two,sub_mul,mul_sub,mul_sub,← pow_two,← pow_two,hA,hB]
  calc
    _ = (1+A-(B+A*B)) + (1+B-(A+B*A)) := by abel
    _ = 0 := by rw [← h,← g]; abel

theorem mirror_eq {l r : List Bool} {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a • ray l = b • ray r) : mirror l = mirror r := by
  have hs := diff_sq (mirror_sq l) (mirror_sq r) (cross hb h.symm) (cross ha h)
  have he : mirror l * mirror r = 1 := Units.ext
    (MatrixAnisotropyBridge.laurent_eq_one_of_sub_one_sq_eq_zero _
      (isometries.mul_mem (mirror_iso l) (mirror_iso r)) hs)
  have hh : mirror r * mirror r = 1 := Units.ext (by rw [Units.val_mul,← pow_two,mirror_sq]; rfl)
  exact mul_right_cancel (he.trans hh.symm)

end
end Burau4.Compass
