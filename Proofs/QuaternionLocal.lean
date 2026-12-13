import Proofs.QuaternionTranslation
import Mathlib.Tactic.LinearCombination

/-! Adjoin a square root of the degenerating coefficient t + t⁻¹.
This puts both off-diagonal blocks of the quaternion cover at
the same order, making the leading bracket an ordinary matrix bracket. -/
namespace Burau4.QuaternionCover
open LaurentPolynomial LaurentNorm
noncomputable section

def bar (z : Gaussian) : Gaussian := ⟨z.re,-z.im⟩

private theorem ht : evalI (T 1) = ⟨0,1⟩ := by rw [evalI,eval₂_T,zpow_one]; rfl
private theorem hu : evalI (T (-1)) = ⟨0,-1⟩ := by rw [evalI,eval₂_T,zpow_neg_one]; rfl

theorem hs : evalI s = 0 := by rw [s,map_add,ht,hu]; rfl

private theorem tu : T 1 * T (-1) = (1 : R) := by rw [← T_add]; exact T_zero

theorem bar_eval (f : R) : evalI (invert f) = bar (evalI f) := by
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have h : C a = (a : R) := by simp
    simp [h,bar]
  | h_add h k =>
    rw [map_add,map_add,map_add,h,k]
    ext <;> simp [bar,add_comm]
  | h_C_mul_T n a ih =>
    rw [T_add,← mul_assoc,map_mul,map_mul,ih,invert_T,hu,map_mul evalI _ (T 1),ht]
    ext <;> simp [bar]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih,invert_T,neg_neg,ht,map_mul evalI _ (T (-1)),hu]
    ext <;> simp [bar]

private theorem normal (f : R) : ∃ g : R,
    f = C (evalI f).re + C (evalI f).im * T 1 + s * g := by
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    refine ⟨0,?_⟩
    simp [evalI]
  | h_add h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    refine ⟨p+q,?_⟩
    simp only [map_add,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    linear_combination hp + hq
  | h_C_mul_T n a ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨(p+C (evalI (C a * T n)).im) * T 1,?_⟩
    rw [T_add,← mul_assoc]
    conv_rhs => rw [map_mul,ht]
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      mul_zero,zero_mul,zero_add,add_zero,neg_one_mul,mul_one,map_neg]
    unfold s at *
    linear_combination T 1 * hp - C (evalI (C a * T n)).im * tu
  | h_C_mul_T_Z n a ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p * T (-1) + C (evalI (C a * T (-n))).re,?_⟩
    rw [sub_eq_add_neg,T_add,← mul_assoc]
    simp only [map_mul evalI _ (T (-1)),hu,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      mul_zero,zero_mul,zero_add,add_zero,neg_one_mul,mul_neg_one,neg_neg,neg_zero,map_neg]
    unfold s at *
    linear_combination T (-1) * hp + C (evalI (C a * T (-n))).im * tu

theorem div_s {f : R} (h : evalI f = 0) : ∃ g, f = s*g := by
  obtain ⟨g,hg⟩ := normal f
  exact ⟨g,by simpa [h] using hg⟩

abbrev Ram := QuadraticAlgebra R s 0
def root : Ram := ⟨0,1⟩
def inc : R →+* Ram := algebraMap R Ram
def reduce : Ram →+* Gaussian where
  toFun x := evalI x.re
  map_zero' := map_zero evalI
  map_one' := map_one evalI
  map_add' x y := map_add evalI x.re y.re
  map_mul' x y := by simp [hs]

@[simp] theorem reduce_inc (x : R) : reduce (inc x) = evalI x := rfl
@[simp] theorem reduce_root : reduce root = 0 := map_zero evalI

theorem root_sq : root*root = inc s := by
  ext <;> simp [root] <;> rfl

theorem regular (x : Ram) (h : root*x = 0) : x = 0 := by
  have hn : s ≠ 0 := by
    intro e
    have hh := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) e
    norm_num [s,eval₂_T] at hh
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [root,hn] at hr hi
  ext <;> simp [hr,hi]

theorem regular_pow {x : Ram} (n : ℕ) (h : root^n * x = 0) : x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (regular _ h)

/-- An entry vanishing at i gives no term of order one in the
square root, since the base coefficient is divisible by its square. -/
theorem first_zero {f : R} (h : evalI f = 0) :
    ∃ z, inc f = root*z ∧ reduce z = 0 := by
  obtain ⟨g,rfl⟩ := div_s h
  exact ⟨root*inc g,by rw [← mul_assoc,root_sq,map_mul],by simp⟩

end
end Burau4.QuaternionCover
