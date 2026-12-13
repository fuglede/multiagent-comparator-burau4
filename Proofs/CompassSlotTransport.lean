import Proofs.CompassSlotForm

/-! The exceptional case is a relation on the middle word alone.
It intertwines the two rank-one operators, hence works for all suffixes. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

private theorem read_rest (d : Bool) (Z : PM) :
    read d (disc • Z - axis d * Z) = 0 := by
  cases d <;> simp [read,axis,disc,projector,qLine,jump,Fin.sum_univ_three,
    Matrix.vecMul,dotProduct] <;> ring

private theorem eq_of_pick {A B : PM} (h : ∀ Z : PM, A * (Z * pick) = B * (Z * pick)) :
    A = B := by
  apply Matrix.ext
  intro i j
  have he := congrArg (fun Z : PM => Z i 0) (h (Matrix.single j 0 1))
  simpa [← mul_assoc,pick,Matrix.mul_apply,Fin.sum_univ_three,Matrix.single_apply] using he

variable {m r : List Bool} {d : Bool}

theorem intertwine_of_image {b : Bool}
    (h : disc • (pencil m * vec d) = read b (pencil m * vec d) • vec b) :
    axis b * pencil m = pencil m * axis d := by
  apply eq_of_pick
  intro Z
  have he := axis_pick b (pencil m * (disc • Z - axis d * Z))
  rw [kernel_of_image h _ (read_rest d Z),zero_smul] at he
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,sub_eq_zero,mul_assoc] at he
  apply smul_right_injective PM disc_ne
  dsimp only
  rw [mul_assoc,mul_assoc,he,axis_pick,mul_smul_comm,mul_smul_comm,smul_comm disc]
  have hh := axis_pick b (pencil m * vec d)
  have hp (e : Bool) : vec e * pick = vec e := by cases e <;> simp [vec,pick]
  rw [mul_assoc,hp] at hh
  exact congrArg (fun A : PM => read d Z • A) (hh.trans h.symm)

theorem Carries.intertwine (h : Carries m d) : projector * pencil m = pencil m * axis d :=
  intertwine_of_image (b := true) (m := m) (d := d) h.image

theorem Carries.flat (h : Carries m d) (r : List Bool) : Flat m r d := by
  have he : planePart * pencil m * axis d = 0 := by
    have hu : planePart * projector = 0 := by
      rw [planePart,sub_mul,smul_mul_assoc,one_mul,proj_square,sub_self]
    rw [mul_assoc,← h.intertwine,← mul_assoc,hu,zero_mul]
  have hf : projector * pencil m * (disc • (1 : PM) - axis d) = 0 := by
    rw [mul_sub,mul_smul_comm,mul_one,mul_assoc projector,← h.intertwine,
      ← mul_assoc,proj_square,smul_mul_assoc,sub_self]
  intro e
  cases e
  · have hh : part false * pencil m * (if d == false then movingPart d else fixedPart d) = 0 :=
      by cases d <;> exact he
    rw [hh,zero_mul]
  · have hh : part true * pencil m * (if d == true then movingPart d else fixedPart d) = 0 :=
      by cases d <;> exact hf
    rw [hh,zero_mul]

theorem flat_iff_carries : Flat m r d ↔ Carries m d := ⟨Flat.carries,fun h => h.flat _⟩

end
end Burau4.Compass.OpenSlot
