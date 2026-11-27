import Proofs.FoldSplit
import Mathlib.Tactic.FinCases

/-! At t = −1, the reduced representation has a rank-two quotient on
which the first and third generators agree. -/
namespace Burau4

open Gen

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ

def upper : Mat2 := !![1, 1; 0, 1]
def lower : Mat2 := !![1, 0; -1, 1]

private def modularGen (i : Gen) : Mat2ˣ :=
  match i with
  | s1 | s3 => ⟨upper, !![1, -1; 0, 1], by decide, by decide⟩
  | s2 => ⟨lower, !![1, 0; 1, 1], by decide, by decide⟩

private def modular : Braid →* Mat2ˣ :=
  lift modularGen (by apply Units.ext; decide) (by apply Units.ext; decide) rfl

/-- The two-dimensional quotient of the specialization at −1. -/
def modularMatrix : Braid →* Mat2 := (Units.coeHom _).comp modular

theorem modular_sigma (i : Gen) : modularMatrix (sigma i) = (modularGen i).val := by
  exact congrArg Units.val (lift_sigma _ _ _ _ _)

theorem modular_fold (x : Braid) : modularMatrix (fold x) = modularMatrix x := by
  have h : modular.comp fold = modular := by
    apply hom_ext
    intro g
    cases g <;> rfl
  exact congrArg Units.val (DFunLike.congr_fun h x)

noncomputable def evalNeg : R →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

noncomputable def specialized : Braid →* Mat3ˣ :=
  (Units.map (evalNeg.mapMatrix (m := Fin 3)).toMonoidHom).comp rho

theorem specialized_sigma (g : Gen) :
    (specialized (sigma g)).val = (genMatrix g).map evalNeg := by
  change (rho (sigma g)).val.map evalNeg = _
  rw [rho_sigma]

private def project : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, -1; 0, 1, 0]

private def intertwining : Subgroup Braid where
  carrier := {x | project * (specialized x).val = (modular x).val * project}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change project * (specialized x).val = (modular x).val * project at hx
    change project * (specialized y).val = (modular y).val * project at hy
    change project * (specialized (x*y)).val = (modular (x*y)).val * project
    simp only [map_mul, Units.val_mul]
    rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
  inv_mem' := by
    intro x hx
    change project * (specialized x).val = (modular x).val * project at hx
    change project * (specialized x⁻¹).val = (modular x⁻¹).val * project
    have h := congrArg (fun a => (modular x)⁻¹.val * a * (specialized x)⁻¹.val) hx
    simpa [Matrix.mul_assoc] using h.symm

private theorem intertwines (x : Braid) : x ∈ intertwining := by
  apply PresentedGroup.generated_by
  intro g
  change project * ((rho (sigma g)).val.map evalNeg) = (modular (sigma g)).val * project
  rw [rho_sigma]
  rw [show modular (sigma g) = modularGen g from lift_sigma _ _ _ _ _]
  have ht : evalNeg t = -1 := by simp [evalNeg, t, LaurentPolynomial.eval₂_T]
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [project, genMatrix, modularGen, upper, lower, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, ht, Matrix.map_apply]

/-- Projection away from the fixed vector gives the integral modular action. -/
theorem specialized_project (x : Braid) :
    (!![1,0,-1; 0,1,0] : Matrix (Fin 2) (Fin 3) ℤ) * (specialized x).val =
      modularMatrix x * !![1,0,-1; 0,1,0] := intertwines x

theorem modular_eq_one_of_rho_eq_one {x : Braid} (hx : rho x = 1) :
    modularMatrix x = 1 := by
  have h := intertwines x
  have hs : specialized x = 1 := by simp [specialized, hx]
  change project * (specialized x).val = (modular x).val * project at h
  rw [hs, Units.val_one, Matrix.mul_one] at h
  let incl : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; 0, 1; 0, 0]
  have section_id : project * incl = 1 := by decide
  have hh := congrArg (fun a => a * incl) h
  simpa [Matrix.mul_assoc, section_id, modularMatrix] using hh.symm

theorem modular_s1 : modularMatrix (sigma s1) = upper := modular_sigma _
theorem modular_s2 : modularMatrix (sigma s2) = lower := modular_sigma _

end Burau4
