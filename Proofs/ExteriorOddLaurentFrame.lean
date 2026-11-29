import Proofs.SignedUnitWords
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact sparse odd-run coefficients in the Laurent frame of the signed syllables. -/

namespace Burau4.ExteriorOddLaurentFrame

open CubePingPong LaurentPolynomial

private noncomputable abbrev u : R := T (-1)

private theorem t_mul_u : t*u = 1 := by
  change (T 1 : R) * T (-1) = 1
  rw [← LaurentPolynomial.T_add]
  rfl

/-- Columns giving the $H$ eigenbasis in the original turn coordinates. -/
noncomputable def frame : M := !![1, t^2, 0; 0, t+t^2, 0; 0, t, -t^2]

noncomputable def firstDiagonal : M := Matrix.diagonal ![-u, 1, -t]

/-- Sparse numerator of the positive square turn followed in written order
by one negative unit. -/
noncomputable def initial : M :=
  !![0, t*(1-t^4), -t^2*(1+t^3);
     0, t^2*(1+t^3), -t^3*(1-t^2);
     -t^3*(1+t), 0, 0]

/-- The normalized action of two further negative units. -/
noncomputable def repeatPair : M :=
  !![1, 0, 0;
     0, 1-t+t^2, t*(t-1);
     0, (t-1)*(1+t^2), t*(1-t+t^2)]

theorem frame_det_ne_zero : frame.det ≠ 0 := by
  have hd : frame.det = -(t^3*(1+t)) := by simp [frame, Matrix.det_fin_three]; ring
  intro hz
  have h := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) (hd.symm.trans hz)
  norm_num [t, eval₂_T] at h

theorem first_intertwines : firstMatrix * frame = frame * firstDiagonal := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [firstMatrix, frame, firstDiagonal, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf
  simp only [t, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
  norm_num

private theorem negativeUnit_val :
    negativeTurn = (!![1, 0, u-1; 1, 0, -1; 1, -t, t-1] : M) := by
  rw [negativeTurn_eq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [firstMatrix, quarterTurnInv, Matrix.mul_apply, Fin.sum_univ_three, t] <;> ring

private theorem positiveSquare_val :
    signedBlockMatrix (2, false) =
      (!![-u^2-1+u, u^2, 1-u; -1, 0, 1; -1+t-t^2, 0, 1-t] : M) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [signedBlockMatrix, pow_two, firstMatrix, quarterTurn,
      Matrix.mul_apply, Fin.sum_univ_three, t] <;> ring

theorem pair_intertwines : (t • negativeTurn^2) * frame = frame * repeatPair := by
  rw [negativeUnit_val]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, frame, repeatPair, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] <;> ring_nf
  all_goals
    simp only [t, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    norm_num
  all_goals ring

theorem initial_intertwines :
    ((-((1+t)*t^3)) • (signedBlockMatrix (2, false) * negativeTurn)) * frame =
      frame * initial := by
  rw [negativeUnit_val, positiveSquare_val]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, initial, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] <;> ring_nf
  all_goals
    simp only [t, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    norm_num
  all_goals ring

private theorem intertwines_pow {A B F : M} (h : A*F = F*B) (n : ℕ) :
    A^n * F = F * B^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc]

theorem first_pow_intertwines (n : ℕ) : firstMatrix^n * frame = frame * firstDiagonal^n :=
  intertwines_pow first_intertwines n

/-- The positive turn of magnitude `n` and `2*k+1` negative units,
with the common Laurent scale for the odd run. -/
noncomputable def scaledInterval (n k : ℕ) : M :=
  ((-((1+t)*t^3)) • (signedBlockMatrix (n, false) * negativeTurn)) *
    (t • negativeTurn^2)^k

theorem scaledInterval_eq (n k : ℕ) :
    scaledInterval n k = (-((1+t)*t^(k+3))) •
      (signedBlockMatrix (n, false) * negativeTurn^(2*k+1)) := by
  rw [scaledInterval, smul_pow, ← pow_mul, smul_mul_smul_comm, mul_assoc, ← pow_succ']
  congr 1
  rw [pow_add]
  ring

theorem odd_runs_intertwine (k : ℕ) :
    scaledInterval 2 k * frame = frame * (initial * repeatPair^k) := by
  rw [scaledInterval, mul_assoc, intertwines_pow pair_intertwines, ← mul_assoc,
    initial_intertwines, mul_assoc]

theorem positive_weight_intertwines (a k : ℕ) :
    scaledInterval (a+2) k * frame = frame * (firstDiagonal^a * (initial * repeatPair^k)) := by
  have hblock : signedBlockMatrix (a+2, false) =
      firstMatrix^a * signedBlockMatrix (2, false) := by
    simp [signedBlockMatrix, pow_add, mul_assoc]
  calc
    _ = firstMatrix^a * (scaledInterval 2 k * frame) := by
      simp only [scaledInterval, hblock, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    _ = _ := by rw [odd_runs_intertwine, ← mul_assoc, first_pow_intertwines, mul_assoc]

noncomputable def firstDiagonalInverse : M := Matrix.diagonal ![-t, 1, -u]

private theorem diagonal_inv : firstDiagonal * firstDiagonalInverse = 1 := by
  rw [firstDiagonal, firstDiagonalInverse, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [t_mul_u]

private theorem first_left_inverse :
    (!![-t, t, 0; 0, 1, 0; 0, u, -u] : M) * firstMatrix = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [firstMatrix, Matrix.mul_apply, Fin.sum_univ_three, t_mul_u]

theorem unit_weight_intertwines (k : ℕ) :
    scaledInterval 1 k * frame = frame * (firstDiagonalInverse * (initial * repeatPair^k)) := by
  have hstep : firstMatrix * scaledInterval 1 k = scaledInterval 2 k := by
    simp [scaledInterval, signedBlockMatrix, pow_two, mul_assoc]
  have h : firstMatrix * (scaledInterval 1 k * frame) =
      firstMatrix * (frame * (firstDiagonalInverse * (initial * repeatPair^k))) := by
    calc
      _ = scaledInterval 2 k * frame := by rw [← mul_assoc, hstep]
      _ = frame * (initial * repeatPair^k) := odd_runs_intertwine k
      _ = _ := by
        rw [← mul_assoc firstMatrix frame, first_intertwines, mul_assoc,
          ← mul_assoc firstDiagonal, diagonal_inv, one_mul]
  have hinv := congrArg (fun A : M => (!![-t, t, 0; 0, 1, 0; 0, u, -u] : M) * A) h
  simpa only [← mul_assoc, first_left_inverse, one_mul] using hinv

end Burau4.ExteriorOddLaurentFrame
