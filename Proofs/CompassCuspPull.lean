import Proofs.CompassCuspReturn

/-! A transported plane cannot contain either of the two distinguished lines. The inverse pairing at minus one is a sum of three signs. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section


theorem adj_step_sign (b : Bool) (Z : ZM) (ih : ∀ i, (Z i 0)^2 = 1) (i : Fin 3) :
    (((step (-1 : ℤ) b).adjugate * Z) i 0)^2 = 1 := by
  cases b <;> fin_cases i <;>
    simp [adjugate_fin_three,step,Matrix.mul_apply,Fin.sum_univ_three,ih]

theorem pull_sign (u : List Bool) (d : Bool) (i : Fin 3) :
    (((mark (pencil u)).adjugate * mark (OpenSlot.vec d)) i 0)^2 = 1 := by
  induction u using List.reverseRecOn generalizing i with
  | nil =>
    rw [show pencil [] = 1 from rfl,map_one,adjugate_one,one_mul]
    cases d <;> fin_cases i <;> simp [mark,OpenSlot.vec]
  | append_singleton u b ih =>
    rw [pencil_append,pencil_cons,show pencil [] = 1 from rfl,mul_one,map_mul,mark_step,
      adjugate_mul_distrib,mul_assoc]
    exact adj_step_sign b _ ih i

theorem pull_read (u : List Bool) (b d : Bool) :
    OpenSlot.read b ((pencil u).adjugate * OpenSlot.vec d) ≠ 0 := by
  intro hz
  have he := congrArg (eval (-1 : ℤ)) hz
  have ht (i : Fin 3) : eval (-1) (((pencil u).adjugate * OpenSlot.vec d) i 0) = 1 ∨
      eval (-1) (((pencil u).adjugate * OpenSlot.vec d) i 0) = -1 := by
    change mark ((pencil u).adjugate * OpenSlot.vec d) i 0 = 1 ∨ mark ((pencil u).adjugate * OpenSlot.vec d) i 0 = -1
    rw [map_mul,show mark (pencil u).adjugate = (mark (pencil u)).adjugate from
      RingHom.map_adjugate (evalRingHom (-1 : ℤ)) (pencil u)]
    exact sq_eq_one_iff.mp (pull_sign u d i)
  generalize (pencil u).adjugate * OpenSlot.vec d = Z at he ht
  have := ht 0
  have := ht 1
  have := ht 2
  cases b <;> simp [OpenSlot.read] at he <;> omega


theorem line_image {d : Bool} {A : PM} (h : OpenSlot.off d A = 0) (hp : A * pick = A) :
    disc • A = OpenSlot.read d A • OpenSlot.vec d := by
  rw [OpenSlot.off,sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at h
  rw [h,← OpenSlot.axis_pick,hp]

theorem miss_line {d b : Bool} (u : List Bool) {Z : PM} (hp : Z * pick = Z)
    (hz : OpenSlot.read b Z = 0) (h : OpenSlot.off d (pencil u * Z) = 0) : Z = 0 := by
  have he := line_image h (by rw [mul_assoc,hp])
  have hg := congrArg (fun A : PM => (pencil u).adjugate * A) he
  rw [mul_smul_comm,← mul_assoc,adjugate_mul,smul_mul_assoc,one_mul,
    mul_smul_comm] at hg
  have hu (x : ℤ[X]) (A : PM) : OpenSlot.read b (x • A) = x * OpenSlot.read b A := by
    cases b <;> simp [OpenSlot.read] <;> ring
  have hh := congrArg (OpenSlot.read b) hg
  rw [hu,hu,hu,hz,mul_zero,mul_zero] at hh
  have hr := (mul_eq_zero.mp hh.symm).resolve_right (pull_read u b d)
  rw [hr,zero_smul] at hg
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hg).resolve_left disc_ne)).resolve_left (det_ne u)
end
end Burau4.Compass.Cusp
