import Proofs.CompassPivotEnergy

/-! If a relative matrix preserves a line, it also preserves the complementary plane. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


variable {u v : List Bool} {d : Bool}

theorem exact_scale {M : PM} (h : Match.part d false * (M * OpenSlot.vec d) = 0) :
    ∃ x : ℤ[X], M * OpenSlot.vec d = x • OpenSlot.vec d := by
  let i : Fin 3 := if d then 0 else 1
  have he : OpenSlot.vec d i 0 = 1 := by cases d <;> rfl
  have hr := Cusp.line_image (d := d) h (Match.picked d M)
  have hc := congrArg (fun Z : PM => Z i 0) hr
  simp only [Matrix.smul_apply,smul_eq_mul,he,mul_one] at hc
  refine ⟨(M * OpenSlot.vec d) i 0,?_⟩
  apply smul_right_injective PM disc_ne
  dsimp only
  rw [hr,← mul_smul,hc]

theorem read_relative {x : ℤ[X]} (h : relative u v * OpenSlot.vec d = x • OpenSlot.vec d) (Z : PM) :
    OpenSlot.read d (relative u v * Z) = x * OpenSlot.read d Z := by
  let n := v.length+2+u.length
  have hx : x.natDegree ≤ n := by
    by_cases hz : x = 0
    · simp [hz]
    let i : Fin 3 := if d then 2 else 0
    have he : OpenSlot.vec d i 0 = X := by cases d <;> rfl
    have hb := OpenSlot.prod_degree (relative_cap u v) (OpenSlot.vec_degree d) i 0
    rw [h,Matrix.smul_apply,smul_eq_mul,he,natDegree_mul hz X_ne_zero,natDegree_X] at hb
    exact Nat.le_of_succ_le_succ hb
  have hr : reflectM (n+1) (x • OpenSlot.vec d) = reflect n x • reflectM 1 (OpenSlot.vec d) := by
    apply Matrix.ext; intro i j
    exact reflect_mul x _ hx (OpenSlot.vec_degree d i j)
  have ht (B : PM) : reflect n x * OpenSlot.read d (relative u v * B) =
      X^n * OpenSlot.read d B := by
    have he := relative_energy u v B (reflectM 1 (OpenSlot.vec d))
    rw [← reflectM_mul (relative_cap u v) (OpenSlot.vec_degree d),h,hr,
      Match.dual_scale,Match.read_dual,Match.read_dual] at he
    have hn : (1+X^2 : ℤ[X]) ≠ 0 := by intro e; simpa using congrArg (eval (0 : ℤ)) e
    apply mul_right_cancel₀ hn
    dsimp only [n] at *
    linear_combination he
  have hu := ht (OpenSlot.vec d)
  rw [h,read_smul,← mul_assoc] at hu
  have hd : OpenSlot.read d (OpenSlot.vec d) = disc := by
    cases d <;> simp [OpenSlot.read,OpenSlot.vec,disc] <;> ring
  rw [hd] at hu
  have hs := mul_right_cancel₀ disc_ne hu
  have hn : reflect n x ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hs
    exact pow_ne_zero n X_ne_zero hs.symm
  apply mul_left_cancel₀ hn
  rw [ht,← mul_assoc,hs]



theorem fixes_axis (h : Match.part d false * (relative u v * OpenSlot.vec d) = 0) :
    Commute (OpenSlot.axis d) (relative u v) := by
  obtain ⟨x,hx⟩ := exact_scale h
  have he (Z : PM) : (OpenSlot.axis d * relative u v) * (Z * pick) =
      (relative u v * OpenSlot.axis d) * (Z * pick) := by
    rw [mul_assoc,← mul_assoc (relative u v),OpenSlot.axis_pick,read_relative hx,mul_smul,
      mul_assoc (relative u v) (OpenSlot.axis d),OpenSlot.axis_pick,mul_smul_comm,hx,
      smul_comm]
  apply Matrix.ext
  intro i j
  have ht := congrArg (fun Z : PM => Z i 0) (he (Matrix.single j 0 1))
  simpa [pick,Matrix.mul_apply,Fin.sum_univ_three,Matrix.single_apply] using ht

def sameLine (u v : List Bool) (d : Bool) :=
  ∃ x y : ℤ[X], x ≠ 0 ∧ y ≠ 0 ∧
    x • (pencil u * OpenSlot.vec d) = y • (pencil v * OpenSlot.vec d)

theorem sameLine.fixes (h : sameLine u v d) :
    Match.part d false * (relative u v * OpenSlot.vec d) = 0 := by
  obtain ⟨x,y,hx,_,he⟩ := h
  apply smul_right_injective PM hx
  dsimp only
  rw [← mul_smul_comm,relative,mul_assoc,← mul_smul_comm,he,mul_smul_comm,
    ← mul_assoc,Match.pull_spec,Match.right_lift,one_mul,mul_smul_comm,Match.left_lift,
    Match.part,ite_eq_right (by decide),sub_mul,smul_mul_assoc,one_mul,Match.on_seed,sub_self,
    Match.lift_zero,smul_zero,smul_zero]
end
end Burau4.Compass.Pivot
