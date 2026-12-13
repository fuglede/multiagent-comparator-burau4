import Proofs.CompassPivotRelation

/-! The normalized action has invariant corner and invariant overlaps for all four pairs of seed lines. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

theorem gauge_seed (a d : Bool) :
    gauge a * OpenSlot.vec d = axisCost a • OpenSlot.vec d := by
  cases a <;> cases d <;> simp [gauge,OpenSlot.vec,axisCost] <;> ring

theorem gauge_read (a d : Bool) (A : PM) :
    OpenSlot.read d (gauge a * A) = axisCost a * OpenSlot.read d A := by
  cases a <;> cases d <;> simp [gauge,OpenSlot.read,axisCost,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem gauge_corner (a : Bool) (A : PM) :
    (gauge a * A) 0 0 = axisCost a * A 0 0 ∧
    (A * gauge a) 0 0 = axisCost a * A 0 0 := by
  cases a <;> simp [gauge,axisCost,Matrix.mul_apply,Fin.sum_univ_three,mul_comm]

theorem read_smul (e : Bool) (p : ℤ[X]) (A : PM) :
    OpenSlot.read e (p • A) = p * OpenSlot.read e A := by
  cases e <;> simp [OpenSlot.read] <;> ring

theorem cancel_cost {a b : Bool} {x y : ℤ[X]}
    (h : x * (axisCost a * axisCost b) = y * (axisCost a * axisCost b)) : x = y :=
  mul_right_cancel₀ (mul_ne_zero (cost_ne a) (cost_ne b)) h

variable {a b : Bool} {u v : List Bool}

theorem EquivAt.corner (h : EquivAt a b u v) :
    unit v * pencil u 0 0 = unit u * pencil v 0 0 := by
  have he := congrArg (fun Z : PM => Z 0 0) h
  simp only [Matrix.smul_apply,smul_eq_mul,(gauge_corner _ _).1,(gauge_corner _ _).2] at he
  apply cancel_cost (a := a) (b := b)
  linear_combination he

theorem EquivAt.overlap (h : EquivAt a b u v) (d e : Bool) :
    unit v * OpenSlot.read e (pencil u * OpenSlot.vec d) =
      unit u * OpenSlot.read e (pencil v * OpenSlot.vec d) := by
  have he := congrArg (fun Z : PM => OpenSlot.read e (Z * OpenSlot.vec d)) h
  simp only [smul_mul_assoc,mul_assoc,gauge_seed,mul_smul_comm,read_smul,gauge_read] at he
  apply cancel_cost (a := a) (b := b)
  linear_combination he

theorem EquivAt.link_eq (h : EquivAt a b u v) :
    unit v * link u = unit u * link v := by
  rw [← OpenSlot.overlap_link,← OpenSlot.overlap_link]
  exact h.overlap true true

end
end Burau4.Compass.Pivot
