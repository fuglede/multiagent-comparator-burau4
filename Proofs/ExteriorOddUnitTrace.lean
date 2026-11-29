module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! Matching costs and the integer specialization for odd runs of negative units. -/

namespace Burau4.ExteriorOddUnitTrace

theorem dimer_order (a b : ℤ) : 1 + (2*b+4) - ((a+2)+(b+2)) = b-a+1 := by
  omega

theorem dimer_sign (a b : ℤ) (h : a % 2 = b % 2) :
    a.negOnePow * b.negOnePow = 1 := by
  rw [← Int.negOnePow_add]
  exact Int.negOnePow_even _ ⟨(a+b)/2, by omega⟩

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

@[expose] def weightStep : IntMatrix :=
  !![0, -1, 1; 0, 1, -1; 0, 1, -1]

@[expose] def unitStep : IntMatrix :=
  !![-1, -3, 2; 1, 3, -2; 1, 3, -2]

@[expose] def reflection : IntMatrix :=
  !![0, 3, -4; -1, -4, 4; -1, -3, 3]

@[expose] def translation (h d : ℤ) : IntMatrix :=
  1 + h • weightStep + d • unitStep

theorem translation_mul (h d h' d' : ℤ) :
    translation h d * translation h' d' = translation (h+h') (d+d') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [translation, weightStep, unitStep, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

theorem reflection_sq : reflection * reflection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection, Matrix.mul_apply, Fin.sum_univ_three]

theorem reflection_mul_translation (h d : ℤ) :
    reflection * translation h d = translation (-h) (-d) * reflection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection, translation, weightStep, unitStep, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

theorem translation_injective {h d h' d' : ℤ}
    (hEq : translation h d = translation h' d') : h = h' ∧ d = d' := by
  have hd := congrFun (congrFun hEq (1 : Fin 3)) (0 : Fin 3)
  have hh := congrFun (congrFun hEq (1 : Fin 3)) (1 : Fin 3)
  norm_num [translation, weightStep, unitStep] at hd hh
  omega

end Burau4.ExteriorOddUnitTrace
