import Proofs.CompassNineEight

/-! The nine lines have equal pairwise overlap, so the state of
a column can be recovered independently of its scalar. -/
namespace Burau4.Compass.Nine
noncomputable section

theorem norm_rep (i : I) : inner (row i) (rep i) = 2 := by fin_cases i <;> decide

theorem overlap (i j : I) :
    inner (row i) (rep j) * inner (row j) (rep i) = if i = j then 4 else 1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem tr_scalar (a : ℕ) : tr ((a : K)*2) = 4*(a : ℤ) := by
  induction a with
  | zero => simp [tr]
  | succ a ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,tr_add,ih,one_mul,show tr 2 = 4 by decide]
    ring


theorem distinguish {i j : I} {x : K} (he : rep i = scale x (rep j)) : i = j ∧ x = 1 := by
  have ha := norm_rep i
  rw [he,inner_scale] at ha
  have hh : i = j := by
    by_contra hn
    have hu := overlap i j
    rw [ite_eq_right hn,he,inner_scale,norm_rep,mul_left_comm,← mul_assoc,ha] at hu
    exact (by decide : (2:K)*2 ≠ 1) hu
  subst j
  rw [norm_rep] at ha
  have hj : x+x = 1+1 := by rw [← mul_two,ha,one_add_one_eq_two]
  have hr := congrArg QuadraticAlgebra.re hj
  have hi := congrArg QuadraticAlgebra.im hj
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] at hr hi
  refine ⟨rfl,?_⟩
  ext
  · omega
  · omega

end
end Burau4.Compass.Nine
