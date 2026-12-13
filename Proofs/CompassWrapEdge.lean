import Proofs.CompassWrap

/-! The two possible wrapped traces have impossible constant
terms for their respective pure residual words. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

theorem pure_p (n : ℕ) (ho : n % 2 = 1) :
    eval 0 (disc * (pencil (List.replicate (3*n) true)).trace) = -1 := by
  have he := congrArg Matrix.trace (p_triples n)
  rw [Matrix.trace_smul,smul_eq_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at he
  have ht := congrArg (eval (0 : ℤ)) he
  have hn : n ≠ 0 := by omega
  have hm : (-1 : ℤ)^n = -1 := (show Odd n by exact Nat.odd_iff.mpr ho).neg_one_pow
  simp only [eval_mul,eval_add,eval_pow,eval_neg,eval_one,hm,tripleScale,eval_X,
    zero_pow (show 3 ≠ 0 by decide),neg_zero,zero_pow hn,zero_mul,add_zero] at ht
  have hp : eval 0 projector.trace = 1 := by
    simp [projector,Matrix.trace,Fin.sum_univ_three]
  rw [hp,neg_one_mul] at ht
  rw [eval_mul]
  linear_combination -ht

theorem pure_q (n : ℕ) (hn : 0 < n) :
    eval 0 (disc * (pencil (List.replicate (3*n) false)).trace) = 2 := by
  have he := congrArg Matrix.trace (q_triples n)
  rw [Matrix.trace_smul,smul_eq_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at he
  rw [he,eval_add,eval_mul]
  have hp : eval 0 qPlane.trace = 2 := by
    norm_num [qPlane,qLine,jump,disc,Matrix.trace,Fin.sum_univ_three]
  simp [hp,tripleScale,hn.ne']

end
end Burau4.Compass.Ray
