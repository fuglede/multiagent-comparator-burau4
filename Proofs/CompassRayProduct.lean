import Proofs.CompassRayAxes

/-! Move the signed permutations to the right of the variable
factors. The remaining factors are powers on the four axes. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

structure Atom where
  a : Axis
  n : ℕ
  m : ℕ
deriving DecidableEq

def turn (d : Bool) (x : Atom) : Atom := ⟨act d x.a,x.n,x.m⟩

def axes : List Cmd → List Atom
  | [] => []
  | .fixed d :: l => (axes l).map (turn d)
  | .grow d m :: l => (if d then ⟨1,0,m⟩ else ⟨2,m,0⟩) :: axes l

def factor (x : Atom) : PM :=
  (X^x.n : ℤ[X]) • line x.a + (X^x.m : ℤ[X]) • rest x.a

def prod (l : List Atom) : PM := (l.map factor).prod

theorem prod_cons (x : Atom) (l : List Atom) : prod (x::l) = factor x * prod l := rfl
theorem prod_append (l r : List Atom) : prod (l++r) = prod l * prod r := by simp [prod]

theorem turn_factor (d : Bool) (x : Atom) :
    step (-1) d * factor x = factor (turn d x) * step (-1) d := by
  simp only [factor,turn,rest,mul_add,mul_sub,mul_smul_comm,mul_one,turn_line,add_mul,
    sub_mul,smul_mul_assoc,one_mul]

theorem turn_prod (d : Bool) (l : List Atom) :
    step (-1) d * prod l = prod (l.map (turn d)) * step (-1) d := by
  induction l with
  | nil => simp [prod]
  | cons x l ih => rw [List.map_cons,prod_cons,prod_cons,← mul_assoc,turn_factor,mul_assoc,ih,mul_assoc]

def perm : List Cmd → PM
  | [] => 1
  | .fixed d :: l => step (-1) d * perm l
  | .grow _ _ :: l => perm l

theorem freeze_form (l : List Cmd) : freeze.mapMatrix (form l) = prod (axes l) * perm l := by
  induction l with
  | nil => simp [form,axes,prod,perm]
  | cons c l ih =>
    cases c with
    | fixed d =>
      rw [form,axes,perm,map_mul,freeze_insert,signed_step,ih,← mul_assoc,turn_prod,mul_assoc]
    | grow d m =>
      rw [form,axes,perm,map_mul,ih,prod_cons,mul_assoc]
      cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false,map_add,freeze_insert,
        scalar_map,map_pow,freeze_X,qPlane,planePart,map_sub,signed_proj,signed_q,
        signed_disc,factor,pow_zero,one_smul,rest]
      rw [add_comm]

def Full (M : PM) := ∀ i j, M i j ≠ 0

theorem Full.step_right {M : PM} (h : Full M) (d : Bool) : Full (M * step (-1) d) := by
  intro i j
  cases d <;> fin_cases j <;> simp [Matrix.mul_apply,step,Fin.sum_univ_three] <;> apply h

theorem Full.perm_right {M : PM} (h : Full M) (l : List Cmd) : Full (M * perm l) := by
  induction l generalizing M with
  | nil => rwa [perm,mul_one]
  | cons c l ih =>
    cases c with
    | fixed d => rw [perm,← mul_assoc]; exact ih (h.step_right d)
    | grow => exact ih h

theorem not_full (l : List Cmd) (i j : Fin 3)
    (h : {k | pencil (word k l) i j = 0}.Infinite) : ¬ Full (prod (axes l)) := by
  have he := congrArg freeze (vanish l i j h)
  rw [map_zero] at he
  intro hh
  apply hh.perm_right l i j
  rw [← freeze_form]
  exact he

end
end Burau4.Compass.Ray
