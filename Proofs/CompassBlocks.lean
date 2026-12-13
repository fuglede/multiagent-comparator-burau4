import Proofs.CompassSeam

/-! Group the steps into P Q^n blocks. After a second change of basis
all block matrices are still polynomial, and increasing a run by
three changes the matrix by a known multiple of a fixed matrix. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def base : PM := Matrix.diagonal ![1,X,X]
def block (n : ℕ) := true :: List.replicate n false

theorem block_pencil (n : ℕ) : pencil (block n) = step X true * (step X false)^n := by
  simp [pencil,block]

def delta (x : ℤ[X]) : PM :=
  let a := x*(1+x)*(1+x+x^2)
  let b := -x^2*(1+x)
  let c := -1-x
  !![a,a,x*a; b,b,x*b; c,c,x*c]

def run : ℕ → PM
  | 0 => !![-1-X,-X-X^2,-X^2; 1,0,0; 0,1,0]
  | 1 => !![1+X+X^2,X+X^2,X+X^2; -1-X,-X,-X-X^2; 0,0,X]
  | 2 => !![-X-2*X^2-X^3,-X-X^2-X^3,-X-X^2-X^3-X^4;
      X+X^2,X+X^2,X+X^2+X^3; 1,0,0]
  | n+3 => run n + ((-X)^n : ℤ[X]) • delta X

private theorem q_cycle : (step (X : ℤ[X]) false ^ 3 - 1) * step X false =
    (-X : ℤ[X]) • (step X false ^ 3 - 1) := by
  rw [pow_succ,pow_two]
  simp [step,Matrix.one_fin_three]
  (repeat' apply And.intro) <;> ring

private theorem q_skip (n : ℕ) :
    (step (X : ℤ[X]) false ^ 3 - 1) * step X false ^ n =
      ((-X)^n : ℤ[X]) • (step X false ^ 3 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n,← mul_assoc,ih,smul_mul_assoc,q_cycle,pow_succ _ n,mul_smul]

private theorem delta_eq :
    step X true * (step X false ^ 3 - 1) * base = base * delta X := by
  rw [pow_succ,pow_two]
  simp [step,Matrix.one_fin_three,base,delta,Matrix.diagonal_fin_three]
  (repeat' apply And.intro) <;> ring


theorem run_eq (n : ℕ) : pencil (block n) * base = base * run n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [block_pencil]
    match n with
    | 0 | 1 | 2 =>
      simp [run,pow_two,step,base,Matrix.diagonal_fin_three]
      (repeat' apply And.intro) <;> ring
    | n+3 =>
      have he := ih n (by omega)
      rw [block_pencil] at he
      have hh := q_skip n
      rw [sub_mul,one_mul,← pow_add,add_comm 3,sub_eq_iff_eq_add] at hh
      rw [run,hh,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,delta_eq,he,
        mul_add,mul_smul_comm,add_comm]

end
end Burau4.Compass
