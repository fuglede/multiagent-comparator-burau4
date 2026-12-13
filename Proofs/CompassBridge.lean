import Proofs.CompassProjection

/-! The two factors on the sides of a P run never vanish.
At -1 each is a sign or a sum of three signs. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem mark_proj : mark projector = !![1,1,-1;1,1,-1;-1,-1,1] := by
  change projector.map (evalRingHom (-1)) = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [projector]

private theorem left_mark (l : List Bool) : Signed (mark (projector * pencil l)) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [show pencil [] = 1 from rfl,mul_one,mark_proj]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  | append_singleton l d ih =>
    rw [pencil_append,pencil_cons,show pencil [] = 1 from rfl,mul_one,← mul_assoc,map_mul,mark_step]
    exact ih.right d

private theorem right_mark (l : List Bool) : Signed (mark (pencil l * projector)) := by
  induction l with
  | nil =>
    rw [show pencil [] = 1 from rfl,one_mul,mark_proj]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  | cons d l ih =>
    rw [pencil_cons,mul_assoc,map_mul,mark_step]
    exact ih.left d

theorem bridge_left_ne (b : Bool) (l : List Bool) : bridge false b l ≠ 0 := by
  intro hz
  have he : mark (projector * pencil l * edge b) 0 0 = 0 := by
    change eval (-1) (bridge false b l) = _
    rw [hz,eval_zero]
  have h := left_mark l
  cases b
  · have hs (i : Fin 3) : mark (projector * pencil l) 0 i = 1 ∨
        mark (projector * pencil l) 0 i = -1 := sq_eq_one_iff.mp (h 0 i)
    simp only [show edge false = projector from rfl,map_mul mark (projector * pencil l),
        mark_proj,Matrix.mul_apply,Fin.sum_univ_three] at he
    have hs0 := hs 0
    have hs1 := hs 1
    have hs2 := hs 2
    simp [-map_mul] at he
    omega
  · rw [show edge true = 1 from rfl,mul_one] at he
    have hh := h 0 0
    simp [he] at hh

theorem bridge_right_ne (a : Bool) (l : List Bool) : bridge a false l ≠ 0 := by
  cases a
  · exact bridge_left_ne _ _
  · intro hz
    have he : mark (pencil l * projector) 0 0 = 0 := by
      change eval (-1) ((pencil l * projector) 0 0) = _
      simp [bridge,edge] at hz
      rw [hz,eval_zero]
    have hh := right_mark l 0 0
    simp [he] at hh

theorem bridge_nonzero {a b : Bool} (h : a = false ∨ b = false) (l : List Bool) :
    bridge a b l ≠ 0 := by
  rcases h with rfl|rfl
  · exact bridge_left_ne _ _
  · exact bridge_right_ne _ _

end
end Burau4.Compass
