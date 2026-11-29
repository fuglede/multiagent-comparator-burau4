import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! An exact certificate for the degree-four rank calculation used by the
simultaneous cap tests. The basis words are the nine Lyndon words of degree
four that use all three letters. -/
namespace Burau4.CapWeightQuartic

private abbrev SquareMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

private abbrev Monomial := List (Fin 3)
private abbrev Expression := List (ℚ × Monomial)

private def product (a b : Expression) : Expression :=
  a.flatMap fun (x, first) => b.map fun (y, second) => (x * y, first ++ second)

private def bracket (a b : Expression) : Expression :=
  product a b ++ (product b a).map fun (coefficient, word) => (-coefficient, word)

private def basisValues : Fin 9 → Expression :=
  let a : Expression := [(1, [0])]
  let b : Expression := [(1, [1])]
  let c : Expression := [(1, [2])]
  ![bracket a (bracket a (bracket b c)),
    bracket a (bracket (bracket a c) b),
    bracket (bracket a b) (bracket a c),
    bracket a (bracket b (bracket b c)),
    bracket (bracket a (bracket b c)) b,
    bracket a (bracket (bracket b c) c),
    bracket (bracket (bracket a c) b) b,
    bracket (bracket a c) (bracket b c),
    bracket (bracket (bracket a c) c) b]

private def weight (cap point : Fin 5) : ℚ :=
  if cap = point then -4 else 1

private def slopeEntry (cap : Fin 5) (color column : Fin 3) : ℚ :=
  weight cap color.succ.castSucc + (if color = column then weight cap 0 else 0)

-- Each factor has only one nonzero row, so there is at most one
-- contributing path in the matrix product of a monomial.
private def capMonomial (cap : Fin 5) (row column : Fin 3) : Monomial → ℚ
  | [a, b, c, d] =>
    if row = a then
      slopeEntry cap a b * slopeEntry cap b c * slopeEntry cap c d * slopeEntry cap d column
    else 0
  | _ => 0

private def capValue (cap : Fin 5) (index : Fin 9) (row column : Fin 3) : ℚ :=
  ((basisValues index).map fun (coefficient, word) =>
    coefficient * capMonomial cap row column word).sum

private def deletionLetter (letter : Fin 3) (target : Fin 2) : ℚ :=
  if letter = 2 then -1 else if letter.val = target.val then 1 else 0

private def deletionValue (word : List (Fin 2)) (index : Fin 9) : ℚ :=
  ((basisValues index).map fun (coefficient, monomial) =>
    coefficient * (List.zipWith deletionLetter monomial word).prod).sum

/-- Nine of the joint degree-four observations. -/
def observations : SquareMatrix 9 := fun r c =>
  (![deletionValue [0,0,0,1] c, deletionValue [0,0,1,1] c, deletionValue [0,1,1,1] c,
     capValue 0 c 0 0, capValue 0 c 0 1, capValue 0 c 1 0,
     capValue 1 c 0 0, capValue 1 c 0 1, capValue 2 c 0 0] : Fin 9 → ℚ) r

private def recorded : SquareMatrix 9 :=
  !![1, 0, 0, 0, 0, 1, 0, 0, 0;
     0, -1, 0, -1, 1, -1, 0, 0, -1;
     0, 0, 0, 0, 0, 0, -1, 0, 1;
     0, -5, 0, -8, 4, -8, -3, 4, -3;
     -12, 11, 4, 12, -12, 4, 9, -8, 9;
     9, -12, 0, -15, 11, -9, -12, 8, -4;
     0, -20, 0, -8, 4, -8, -8, 4, -8;
     -12, -24, -16, -8, 8, -16, -16, 12, -16;
     0, 0, 0, -8, 4, -8, 12, 4, -8]

private def certificate : SquareMatrix 9 :=
  !![-40, -20, 60, 16, -16, -20, 5, -4, -1;
     0, 0, -20, 4, 0, 0, -2, 0, -2;
     0, 0, -80, -17, 13, 20, -3, 2, 0;
     -60, -20, 0, -8, -4, 0, 2, -1, 1;
     0, 20, -40, -24, 12, 20, -4, 3, 3;
     60, 20, -60, -16, 16, 20, -5, 4, 1;
     0, 0, 20, -4, 0, 0, 1, 0, 3;
     0, -20, -60, -20, 12, 20, -3, 3, 3;
     0, 0, 40, -4, 0, 0, 1, 0, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem observations_eq : observations = recorded := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem certificate_mul : certificate * recorded = (20 : ℚ) • (1 : SquareMatrix 9) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [certificate, recorded, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]

/-- Zero observations force every coefficient in the degree-four basis to vanish. -/
theorem joint_observations_injective : Function.Injective observations.mulVec := by
  intro a b h
  have h' := congrArg certificate.mulVec h
  simp only [Matrix.mulVec_mulVec, observations_eq, certificate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h'
  funext i
  have hi : (20 : ℚ) * a i = (20 : ℚ) * b i := congrFun h' i
  exact mul_left_cancel₀ (by decide : (20 : ℚ) ≠ 0) hi

end Burau4.CapWeightQuartic
