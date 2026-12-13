import Proofs.CompassBlocks

/-! A rank-one formula for changing the length of one run, with
arbitrary words on its left and right. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def jump : PM :=
  !![-X^2,-X,-X^2; -X,-1,-X; X,1,X]

theorem jump_outer :
    jump = (!![-X; -1; 1] : Matrix (Fin 3) (Fin 1) ℤ[X]) * !![X,1,X] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,jump,pow_two]

theorem q_three :
    step X false ^ 3 = 1 + (1+X : ℤ[X]) • jump := by
  rw [pow_succ,pow_two]
  simp [step,Matrix.one_fin_three,jump]
  (repeat' apply And.intro) <;> ring

theorem jump_q : jump * step X false = (-X : ℤ[X]) • jump := by
  simp [step,jump]
  (repeat' apply And.intro) <;> ring

theorem jump_pow (n : ℕ) :
    jump * step X false ^ n = ((-X)^n : ℤ[X]) • jump := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,jump_q,← mul_smul,pow_succ]

def vary (l r : List Bool) (n : ℕ) :=
  pencil (l ++ List.replicate n false ++ r) 0 0

def response (l r : List Bool) := (pencil l * jump * pencil r) 0 0

theorem vary_succ (l r : List Bool) (n : ℕ) :
    vary l r (n+3) = vary l r n + (1+X) * ((-X)^n * response l r) := by
  have he (m : ℕ) : pencil (List.replicate m false) = step X false ^ m := by simp [pencil]
  unfold vary response
  rw [pencil_append,pencil_append,pencil_append,pencil_append,he,he,add_comm n 3,
    pow_add,q_three,add_mul,one_mul,smul_mul_assoc,jump_pow,mul_add,add_mul,
    mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
  rfl

def mark : PM →+* ZM := (evalRingHom (-1)).mapMatrix

theorem mark_step (d : Bool) : mark (step X d) = step (-1) d := by
  change (step X d).map (evalRingHom (-1)) = _
  apply Matrix.ext
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> simp [step]

theorem mark_jump : mark jump = !![-1,1,-1;1,-1,1;-1,1,-1] := by
  change jump.map (evalRingHom (-1)) = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [jump]

end
end Burau4.Compass
