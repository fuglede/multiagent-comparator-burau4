import Proofs.ReflectionWords
import Mathlib.NumberTheory.Zsqrtd.Basic

/-! Exact affine specialization of reflection squares at the fourth root. -/
namespace Burau4.ReflectionFourthRoot

open Matrix LaurentPolynomial ReflectionWords

abbrev Gaussian := Zsqrtd (-1)

def imaginary : Gaussian := ⟨0, 1⟩

def parameter : Gaussianˣ :=
  ⟨imaginary, -imaginary, by decide +kernel, by decide +kernel⟩

noncomputable def specialize : R →+* Gaussian :=
  LaurentPolynomial.eval₂ (Int.castRingHom Gaussian) parameter

private theorem specialize_t : specialize t = imaginary := by
  simp [specialize, t, LaurentPolynomial.eval₂_T, parameter]

private theorem specialize_u : specialize (T (-1)) = -imaginary := by
  simp [specialize, LaurentPolynomial.eval₂_T]
  rfl

structure Affine where
  linear : Matrix (Fin 2) (Fin 2) Gaussian
  offset : Fin 2 → Gaussian

def Affine.identity : Affine := ⟨1, 0⟩

def Affine.multiply (x y : Affine) : Affine :=
  ⟨x.linear * y.linear, x.offset ᵥ* y.linear + y.offset⟩

def Affine.toMatrix (x : Affine) : Matrix (Fin 3) (Fin 3) Gaussian :=
  !![x.linear 0 0, x.linear 0 1, 0;
     x.linear 1 0, x.linear 1 1, 0;
     x.offset 0, x.offset 1, 1]

private theorem Affine.toMatrix_identity : Affine.identity.toMatrix = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Affine.toMatrix, Affine.identity]

private theorem Affine.toMatrix_multiply (x y : Affine) :
    (x.multiply y).toMatrix = x.toMatrix * y.toMatrix := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Affine.toMatrix, Affine.multiply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]

private theorem Affine.toMatrix_injective : Function.Injective Affine.toMatrix := by
  intro x y h
  have hlinear : x.linear = y.linear := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact congrArg (fun M => M 0 0) h
    · exact congrArg (fun M => M 0 1) h
    · exact congrArg (fun M => M 1 0) h
    · exact congrArg (fun M => M 1 1) h
  have hoffset : x.offset = y.offset := by
    funext i
    fin_cases i
    · exact congrArg (fun M => M 2 0) h
    · exact congrArg (fun M => M 2 1) h
  cases x
  cases y
  simp_all

def generator : Color → Affine
  | none => ⟨!![0,1;1,0], 0⟩
  | some false => ⟨!![0,imaginary;-imaginary,0], 0⟩
  | some true => ⟨!![1,0;0,-1], ![0,1-imaginary]⟩

private theorem specialize_generator (c : Color) :
    (generator c).toMatrix = specialize.mapMatrix (reflection c).val := by
  let u : R := T (-1)
  let s : R := t+u
  let S : M := !![0,1,0;1,0,0;0,0,1]
  cases c with
  | none =>
      rw [reflection_none]
      change (generator none).toMatrix = specialize.mapMatrix S
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [generator, Affine.toMatrix, S, RingHom.mapMatrix_apply, Matrix.map_apply]
  | some c =>
      cases c
      · rw [reflection_a, NormalizedReflectionFrame.folded, FreeGroup.lift_apply_of, Units.val_mul]
        change (generator (some false)).toMatrix =
          specialize.mapMatrix (Matrix.diagonal ![-u,-t,1] * S)
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [generator, Affine.toMatrix, S, u, RingHom.mapMatrix_apply, Matrix.map_apply,
            Matrix.diagonal_mul, specialize_t, specialize_u]
      · rw [reflection_b, NormalizedReflectionFrame.folded, FreeGroup.lift_apply_of]
        change (generator (some true)).toMatrix =
          specialize.mapMatrix (S * (S * !![1,0,0;0,s-1,s*(1-u);0,1-t,-(s-1)]))
        have hS : S * S = 1 := by
          exact congrArg Units.val NormalizedReflectionFrame.swap_square
        rw [← Matrix.mul_assoc, hS, one_mul]
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [generator, Affine.toMatrix, s, u, RingHom.mapMatrix_apply, Matrix.map_apply,
            specialize_t, specialize_u]

def evaluate : List Color → Affine
  | [] => Affine.identity
  | c :: tail => (generator c).multiply (evaluate tail)

theorem evaluate_eq_specialize (L : List Color) :
    (evaluate L).toMatrix = specialize.mapMatrix (ReflectionWords.eval L).val := by
  induction L with
  | nil =>
      rw [evaluate, Affine.toMatrix_identity]
      change _ = specialize.mapMatrix 1
      rw [map_one]
  | cons c tail ih =>
      change ((generator c).multiply (evaluate tail)).toMatrix =
        specialize.mapMatrix ((reflection c).val * (ReflectionWords.eval tail).val)
      rw [Affine.toMatrix_multiply, specialize_generator, ih, map_mul]

/-- Any integral kernel square passes the affine test at \(t=i\). -/
theorem affine_square_of_kernel {L : List Color}
    (h : rho (foldFree (decodedSquare L)) = 1) :
    (evaluate L).multiply (evaluate L) = Affine.identity := by
  have square := (NormalizedReflectionFrame.rho_eq_one_iff _).mp h
  rw [decodedSquare_eval] at square
  have matrix_square := congrArg Units.val square
  rw [pow_two, Units.val_mul, Units.val_one] at matrix_square
  apply Affine.toMatrix_injective
  rw [Affine.toMatrix_multiply, Affine.toMatrix_identity, evaluate_eq_specialize,
    ← map_mul, matrix_square, map_one]

end Burau4.ReflectionFourthRoot
