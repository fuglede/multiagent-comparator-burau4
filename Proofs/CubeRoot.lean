import Statement
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Tactic.LinearCombination

/-! The first jet at a primitive cube root detects the entire exponent
of a monomial modulo the square of 1 + z + z⁻¹. -/
namespace Burau4.TurnCollection.Sides
open LaurentPolynomial
noncomputable section

def S : R := -T 1 + -T (-1)
def P : R := 1-S

private abbrev K := QuadraticAlgebra ℤ (-1) (-1)
private def root : Kˣ :=
  ⟨⟨0,1⟩,⟨-1,-1⟩,by rfl,by rfl⟩

private def dual (x y : K) : DualNumber K := (x,y)
@[simp] private theorem fst_dual (x y : K) : (dual x y).fst = x := rfl
@[simp] private theorem snd_dual (x y : K) : (dual x y).snd = y := rfl
@[simp] private theorem fst_mul (x y : DualNumber K) : (x*y).fst = x.fst*y.fst := rfl
@[simp] private theorem snd_mul (x y : DualNumber K) : (x*y).snd = x.fst*y.snd + x.snd*y.fst := rfl

private def tangent (x : Kˣ) (n : ℤ) : (DualNumber K)ˣ where
  val := dual x.val (n*x.val)
  inv := dual x.inv (-n*x.inv)
  val_inv := by
    apply TrivSqZeroExt.ext
    · exact x.val_inv
    · change x.val*(-(n : K)*x.inv) + n*x.val*x.inv = 0
      ring
  inv_val := by
    apply TrivSqZeroExt.ext
    · exact x.inv_val
    · change x.inv*((n : K)*x.val) + -n*x.inv*x.val = 0
      ring

private def powers (x : Kˣ) : Multiplicative ℤ →* (DualNumber K)ˣ where
  toFun n := tangent (x^n.toAdd) n.toAdd
  map_one' := by
    apply Units.ext
    apply TrivSqZeroExt.ext <;> simp [tangent]
  map_mul' n m := by
    apply Units.ext
    apply TrivSqZeroExt.ext <;> simp [tangent,zpow_add]
    ring

private def jet (x : Kˣ) : R →+* DualNumber K :=
  eval₂ (Int.castRingHom _) (tangent x 1)

private theorem monomial (x : Kˣ) (n : ℤ) :
    jet x (T n) = dual (x^n).val (n*(x^n).val) := by
  rw [jet,eval₂_T]
  have h := congrArg Units.val (map_zpow (powers x) (Multiplicative.ofAdd (1 : ℤ)) n).symm
  simpa [powers,tangent] using h

theorem cube_jet {m n : ℤ} {f g : R}
    (h : T m + P^2*f = T n + P^2*g) : m = n := by
  have hp : (jet root P).fst = 0 := by
    simp only [P,S,map_sub,map_one,map_add,map_neg,monomial,zpow_one,zpow_neg_one]
    rfl
  have hz : jet root (P^2) = 0 := by
    rw [map_pow,pow_two]
    apply TrivSqZeroExt.ext <;> simp [hp]
  have e := congrArg (jet root) h
  simp only [map_add,map_mul,hz,zero_mul,add_zero,monomial] at e
  have ef : (root^m).val = (root^n).val := congrArg TrivSqZeroExt.fst e
  have es : (m : K)*(root^m).val = (n : K)*(root^n).val := congrArg TrivSqZeroExt.snd e
  rw [ef] at es
  exact_mod_cast (root^n).isUnit.mul_right_cancel es

theorem first_jet_shape {u v w u' v' w' : ℤ} (hw : u+v = w) (hw' : u'+v' = w')
    (h : P*T w - T u - T v = P*T w' - T u' - T v') : w = w' := by
  have he := congrArg TrivSqZeroExt.snd (congrArg (jet 1) h)
  simp [P,S,monomial] at he
  have he' : (w : K) * 2 = (w' : K) * 2 := by
    subst w w'
    push_cast at *
    linear_combination he
  have hz := congrArg QuadraticAlgebra.re he'
  simp at hz
  exact hz.resolve_right (by change (2 : ℤ) ≠ 0; decide)

end
end Burau4.TurnCollection.Sides
