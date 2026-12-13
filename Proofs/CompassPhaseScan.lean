import Proofs.CompassPhaseCenter
import Proofs.CompassScan

/-! The one-sided moment computes the exponent of the twisted
coordinate at a corner zero. Compare with the two-sided moment. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def pos (w : List Bool) (i : Fin 3) : ℤ := (-1)^w.length * eval 1 (pencil w i 0)

def indexB (w : List Bool) : ℤ := (-1)^w.length * eval 1 (derivative (bridge false true w))

theorem pos_sum (w : List Bool) : pos w 0 + pos w 1 + pos w 2 = 1 := by
  unfold pos
  rw [← mul_add,← mul_add,column_total,← pow_two,← pow_mul,Nat.mul_comm,pow_mul]
  simp

theorem pos_p (w : List Bool) :
    (pos (true::w) 0,pos (true::w) 1,pos (true::w) 2) =
      (2-pos w 2,-pos w 0,-pos w 1) := by
  have he := pos_sum w
  unfold pos at *
  rw [pencil_cons]
  simp [step,Matrix.mul_apply,Fin.sum_univ_three,pow_succ]
  linear_combination 2 * he

theorem pos_q (w : List Bool) :
    (pos (false::w) 0,pos (false::w) 1,pos (false::w) 2) =
      (2-pos w 1,-pos w 2,-pos w 0) := by
  have he := pos_sum w
  unfold pos at *
  rw [pencil_cons]
  simp [step,Matrix.mul_apply,Fin.sum_univ_three,pow_succ]
  linear_combination 2 * he

theorem indexB_p (w : List Bool) : indexB (true::w) = indexB w := by
  simp [indexB,bridge_left,pow_succ]

theorem indexB_q (w : List Bool) : indexB (false::w) = indexB w - pos w 2 := by
  have hh : bridge false true (false::w) = -bridge false true w + (X-1)*pencil w 2 0 := by
    simp [bridge,edge,projector,pencil_cons,step,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct]
    ring
  simp [indexB,hh,pow_succ,derivative_mul,pos]
  ring

theorem phase_deriv (w : List Bool) (a : ℕ) :
    (-1 : ℤ)^w.length * eval 1 (derivative (phase w a)) = a := by
  rw [phase,derivative_C_mul_X_pow]
  have he : ((-1 : ℤ)^w.length)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  simp only [eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,← mul_assoc,← pow_two,he,one_mul]

theorem corner_indices {w : List Bool} (hz : pencil w 0 0 = 0)
    {a b : ℕ} (ha : planeSum w = phase w a) (hb : planeTwist w = phase w b) :
    pos w 0 = 0 ∧ indexB w = b ∧ pos w 2 = (b : ℤ) - a := by
  have he : bridge false true w = phase w b := by
    rw [← hb]
    simp [planeTwist,bridge,edge,projector,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,hz]
  refine ⟨by simp [pos,hz],by rw [indexB,he,phase_deriv],?_⟩
  have ht := phase_deriv w a
  have hu := phase_deriv w b
  rw [← ha] at ht
  rw [← hb] at hu
  simp [planeSum,planeTwist,hz,derivative_mul] at ht hu
  unfold pos
  linear_combination hu - ht

end
end Burau4.Compass
