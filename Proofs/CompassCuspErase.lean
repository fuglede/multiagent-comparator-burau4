import Proofs.CompassCuspFirst

/-! A Q block just before a P block can lose a triple from each if the intervening word carries P to Q. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open OpenSlot (cube MinimalLine Carries)

theorem erase_qp {m : List Bool} (h : qPlane * (pencil m * OpenSlot.vec true) = 0) :
    pencil (cube false ++ m ++ cube true) = (X^3 : ℤ[X]) • pencil m := by
  have he : qLine * pencil m = pencil m * projector :=
    OpenSlot.intertwine_of_image (m := m) (b := false) (d := true)
      (line_image (d := false) h (picked _))
  have hg : qLine * pencil m * projector = disc • (pencil m * projector) := by
    rw [he,mul_assoc,proj_square,mul_smul_comm]
  have hq : step X false ^ 3 = 1 - (1+X : ℤ[X]) • qLine := by
    simp [q_three,qLine,sub_eq_add_neg]
  rw [pencil_append,pencil_append,OpenSlot.cube_eq,OpenSlot.cube_eq,p_cube,hq]
  simp only [scalar,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hg]
  rw [he]
  unfold disc
  module

theorem no_erase {l r m : List Bool} (h : MinimalLine (l ++ (cube false ++ m ++ cube true) ++ r))
    (hl : false ∈ l) : qPlane * (pencil m * OpenSlot.vec true) ≠ 0 := by
  intro he
  have ht := h.returns
  rw [Carries,pencil_append,pencil_append,erase_qp he,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm] at ht
  have hr : Carries (l ++ m ++ r) true := by
    rw [Carries,pencil_append,pencil_append]
    exact (smul_eq_zero.mp ht).resolve_left (pow_ne_zero _ X_ne_zero)
  have := h.shortest _ (by simp [hl]) hr (by simp; omega) (by simp; omega)
  simp [cube] at this
  omega


theorem no_pair {w u v m : List Bool} {a b : ℕ} (h : MinimalLine w)
    (he : w = u ++ (List.replicate a false ++ (m ++ (List.replicate b true ++ v))))
    (ha : 3 < a) (hb : 3 ≤ b) : qPlane * (pencil m * OpenSlot.vec true) ≠ 0 := by
  let l := u ++ List.replicate (a-3) false
  let r := List.replicate (b-3) true ++ v
  have hw : w = l ++ (cube false ++ m ++ cube true) ++ r := by
    rw [he,show a = (a-3)+3 by omega,show b = 3+(b-3) by omega]
    simp only [l,r,cube,List.replicate_add,List.append_assoc]
  rw [hw] at h
  exact no_erase h (by simp [l]; omega)
end
end Burau4.Compass.Cusp
