import Proofs.ReflectionSupport
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An obstruction to self-adjoint products of three normalized turns. -/
namespace Burau4.ThreeTurnMatrix

open LaurentPolynomial Matrix

noncomputable section

abbrev L := LaurentPolynomial ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) L

@[simp] private theorem bar_bar (p : L) : invert (invert p) = p := involutive_invert p

structure Turn where
  c : L
  d : L
  sign : L
  c_ne : c ≠ 0
  d_ne : d ≠ 0
  sign_sq : sign * sign = 1
  sign_inv : invert sign = sign
  sign_degree : sign.degree = 0

private theorem Turn.sign_ne (a : Turn) : a.sign ≠ 0 := by
  intro h
  simpa [h] using a.sign_sq

/-- Swap of the first two lines followed by the two-dimensional isometry. -/
def Turn.matrix (a : Turn) (s : L) : Mat :=
  !![0, 1, 0; a.d, 0, -(s*a.sign*invert a.c); a.c, 0, a.sign*invert a.d]

def form (s : L) : Mat := diagonal ![1,1,s]

def SelfAdjoint (s : L) (X : Mat) : Prop :=
  form s * X = ((X.map invert).transpose) * form s

private theorem prod_sign {a b c : Turn} (h : a.sign*b.sign*c.sign=1) :
    a.sign*b.sign=c.sign := by
  apply mul_right_cancel₀ c.sign_ne
  rw [h, c.sign_sq]

private theorem diagonal_relation {s : L} {a b c : Turn} (hs : s ≠ 0)
    (hs' : invert s = s) (h : SelfAdjoint s (a.matrix s*b.matrix s*c.matrix s)) :
    invert b.c*c.c = b.c*invert c.c := by
  have e := congrArg (fun X : Mat => X 0 0) h
  simp [form, Turn.matrix, Matrix.mul_apply, Fin.sum_univ_three, hs', b.sign_inv] at e
  apply mul_left_cancel₀ (mul_ne_zero hs b.sign_ne)
  simpa only [mul_assoc] using e

private theorem second_relation {s : L} {a b c : Turn}
    (hs' : invert s = s) (hprod : a.sign*b.sign*c.sign=1)
    (h : SelfAdjoint s (b.matrix s*c.matrix s*a.matrix s)) :
    c.d * (1+s*a.sign*b.c*invert a.c) = invert a.d*invert b.d := by
  have e := congrArg (fun X : Mat => X 0 1) h
  simp [form, Turn.matrix, Matrix.mul_apply, Fin.sum_univ_three, hs', b.sign_inv, c.sign_inv] at e
  have hbc : b.sign*c.sign = a.sign := prod_sign (by simpa [mul_comm,mul_left_comm,mul_assoc] using hprod)
  linear_combination e - s*b.c*c.d*invert a.c*hbc

private theorem third_relation {s : L} {a b c : Turn}
    (hs : s ≠ 0) (hs' : invert s = s) (hprod : a.sign*b.sign*c.sign=1)
    (h : SelfAdjoint s (a.matrix s*b.matrix s*c.matrix s)) :
    -a.sign*b.c*c.d = a.c*c.d+c.sign*invert a.d*invert b.d*c.c := by
  have e := congrArg (fun X : Mat => X 2 0) h
  simp [form, Turn.matrix, Matrix.mul_apply, Fin.sum_univ_three, hs', b.sign_inv, c.sign_inv] at e
  have hab : a.sign*b.sign = c.sign := prod_sign hprod
  have hbc : b.sign*c.sign = a.sign := prod_sign (by simpa [mul_comm,mul_left_comm,mul_assoc] using hprod)
  apply mul_left_cancel₀ hs
  linear_combination -e + s*invert a.d*invert b.d*c.c*hab + s*b.c*c.d*hbc

/-- A cyclically self-adjoint product of three turns with nonzero transverse
coefficients is impossible when the scalar weight has positive degree. -/
theorem three_turns_impossible {s : L} (hs : (0 : WithBot ℤ) < s.degree)
    (hs' : invert s = s) (a b c : Turn) (hprod : a.sign*b.sign*c.sign=1)
    (h₀ : SelfAdjoint s (a.matrix s*b.matrix s*c.matrix s))
    (h₁ : SelfAdjoint s (b.matrix s*c.matrix s*a.matrix s))
    (h₂ : SelfAdjoint s (c.matrix s*a.matrix s*b.matrix s)) : False := by
  have hsne : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hab := diagonal_relation hsne hs' h₂
  have hca := diagonal_relation hsne hs' h₁
  have hac : invert a.c*c.c = a.c*invert c.c := by
    linear_combination -hca
  have hy := second_relation hs' hprod h₁
  have hz := third_relation hsne hs' hprod h₀
  have hzero : (a.c+a.sign*b.c+c.sign*c.c+s*a.sign*c.sign*b.c*invert a.c*c.c)*c.d=0 := by
    linear_combination -hz + c.sign*c.c*hy
  exact ReflectionSupport.balanced_sum_ne_zero a.c_ne b.c_ne c.c_ne hs
    a.sign_degree c.sign_degree hab hac ((mul_eq_zero.mp hzero).resolve_right c.d_ne)

end
end Burau4.ThreeTurnMatrix
