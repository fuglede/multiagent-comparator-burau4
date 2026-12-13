import Proofs.CompassMatchNorm

/-! Orthogonality of each line and its corresponding plane over the Laurent ring. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

theorem read_dual (d : Bool) (A : PM) :
    energy A (reflectM 1 (OpenSlot.vec d)) = (1+X^2) * OpenSlot.read d A := by
  cases d <;> simp [energy,reflectM,OpenSlot.read,OpenSlot.vec,reflect_one,reflect_neg] <;> ring

theorem dual_scale (p : ℤ[X]) (A B : PM) : energy A (p • B) = p * energy A B := by
  simp only [energy,Matrix.smul_apply,smul_eq_mul]
  ring

theorem expand (A B C D : PM) :
    energy (A+B) (C+D) = energy A C + energy B D + energy A D + energy B C := by
  simp only [energy,Matrix.add_apply]
  ring

theorem perp {A : PM} {d : Bool} (hr : OpenSlot.read d A = 0) (p : ℤ[X]) :
    colNorm (A + p • OpenSlot.vec d) = colNorm A + rating p * base := by
  obtain ⟨n,hn⟩ := some_cap A
  let k := n + p.natDegree
  have hp : p.natDegree ≤ k := by unfold k; omega
  have ha := hn.mono (show n ≤ k+1 by unfold k; omega)
  have hb : cap (k+1) (p • OpenSlot.vec d) := fun i j =>
    natDegree_mul_le.trans (Nat.add_le_add hp (OpenSlot.vec_degree d i j))
  have hs : cap (k+1) (A + p • OpenSlot.vec d) := fun i j =>
    (natDegree_add_le _ _).trans (max_le (ha i j) (hb i j))
  have he : reflectM (k+1) (A + p • OpenSlot.vec d) =
      reflectM (k+1) A + reflectM (k+1) (p • OpenSlot.vec d) := by
    apply Matrix.ext; intro i j
    simp [reflectM,reflect_add]
  have hq : reflectM (k+1) (p • OpenSlot.vec d) =
      reflect k p • reflectM 1 (OpenSlot.vec d) := by
    apply Matrix.ext; intro i j
    exact reflect_mul p _ hp (OpenSlot.vec_degree d i j)
  apply mul_left_cancel₀ (pow_ne_zero (k+1+1) (left_ne_zero_of_mul_eq_one uz))
  rw [← energy_laurent hs,he,expand,OpenSlot.energy_scale _ _ (reflectM _ A),OpenSlot.energy_read d A _ ha,hr,
    reflect_zero,mul_zero,mul_zero,add_zero,
    show energy A (reflectM (k+1) (p • OpenSlot.vec d)) = 0 by
      rw [hq,dual_scale,read_dual,hr,mul_zero,mul_zero],
    add_zero,map_add,energy_laurent ha,energy_laurent hb,norm_scale,norm_vec,mul_add]


theorem norm_plane (d : Bool) {A : PM} (ha : A * pick = A) :
    colNorm (part d false * A) =
      delta * colNorm A - rating (OpenSlot.read d A) * base := by
  have he := OpenSlot.axis_pick d A
  rw [ha] at he
  have hg : part d false * A + OpenSlot.read d A • OpenSlot.vec d = disc • A := by
    simp [part,sub_mul,he]
  have hh := perp (A := part d false * A) (d := d) (OpenSlot.off_read d A) (OpenSlot.read d A)
  rw [hg,norm_scale] at hh
  exact eq_sub_of_add_eq hh.symm

theorem picked (d : Bool) (M : PM) : (M * OpenSlot.vec d) * pick = M * OpenSlot.vec d := by
  rw [mul_assoc]
  cases d <;> simp [OpenSlot.vec,pick]

theorem picked_zero {A : PM} (ha : A * pick = A) (h : colNorm A = 0) : A = 0 := by
  rw [← ha]
  apply Matrix.ext; intro i j
  fin_cases j <;> simp [pick,Matrix.mul_apply,Fin.sum_univ_three,norm_zero h]
end
end Burau4.Compass.Match
