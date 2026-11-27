import Statement.Fold
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-! An affine action on a free group detects every nontrivial word in the two
folding generators of the four-strand braid group. Adapted from the companion
project’s `Burau4/Folding.lean` by inverting its two free generators. -/
namespace Burau4

open Gen

namespace Folding

private abbrev F := FreeGroup Bool
private abbrev x : F := FreeGroup.of false
private abbrev y : F := FreeGroup.of true

/-- Substitution on the two letters of a free group. -/
private def subst (a b : F) : F →* F := FreeGroup.lift (fun i => if i then b else a)

@[simp] private theorem subst_x (a b : F) : subst a b x = a := by simp [subst, x]
@[simp] private theorem subst_y (a b : F) : subst a b y = b := by simp [subst, y]

private def u := subst x (x⁻¹ * y)
private def ui := subst x (x * y)
private def v := subst y (y * x⁻¹ * y)
private def vi := subst (x * y⁻¹ * x) x

private theorem subst_ext {f g : F →* F} (hx : f x = g x) (hy : f y = g y) : f = g :=
  FreeGroup.ext_hom _ _ (fun b => by cases b <;> assumption)

private def permOf (f g : F →* F)
    (hl : g.comp f = MonoidHom.id _) (hr : f.comp g = MonoidHom.id _) : Equiv.Perm F where
  toFun := f
  invFun := g
  left_inv z := DFunLike.congr_fun hl z
  right_inv z := DFunLike.congr_fun hr z

private def U : Equiv.Perm F := permOf u ui
  (by apply subst_ext <;> simp [u, ui])
  (by apply subst_ext <;> simp [u, ui])

private def V : Equiv.Perm F := permOf v vi
  (by apply subst_ext <;> simp [v, vi])
  (by apply subst_ext <;> simp [v, vi])

private theorem uvu (z : F) : u (v (u z)) = v (u (v z)) := by
  have h : u.comp (v.comp u) = v.comp (u.comp v) := by
    apply subst_ext <;> simp [u, v] <;> group
  exact DFunLike.congr_fun h z

private def actionGen : Gen → Equiv.Perm F
  | s1 => U
  | s2 => V
  | s3 => Equiv.mulLeft x * U

private def action : Braid →* Equiv.Perm F := lift actionGen
  (by ext z; exact uvu z)
  (by
    ext z
    change v (x * u (v z)) = x * u (v (x * u z))
    simp only [map_mul]
    rw [uvu]
    simp [u, v, mul_assoc])
  (by
    ext z
    change u (x * u z) = x * u (u z)
    simp [u])

private theorem action_a : action foldA = Equiv.mulLeft x := by
  simp [foldA, action, actionGen, mul_assoc]

private theorem action_b : action foldB = Equiv.mulLeft y := by
  simp only [foldB, map_mul, map_inv, action_a]
  apply mul_inv_eq_iff_eq_mul.mpr
  simp only [action, lift_sigma]
  ext z
  change v (x * z) = y * v z
  simp [v]

private theorem action_free : action.comp foldFree = MulAction.toPermHom F F := by
  apply FreeGroup.ext_hom
  intro b
  cases b <;> simp [foldFree, action_a, action_b] <;> rfl

/-- Evaluating the action of a two-letter braid word on the identity
recovers the original freely reduced group element. -/
private theorem recover (w : F) : (action (foldFree w)) 1 = w := by
  have h := DFunLike.congr_fun action_free w
  change action (foldFree w) = _ at h
  rw [h]
  change w * 1 = w
  exact mul_one w

end Folding

/-- The two-folding generators freely generate a subgroup of the Artin group. -/
theorem foldFree_injective : Function.Injective foldFree :=
  (show Function.LeftInverse (fun g => (Folding.action g) 1) foldFree from Folding.recover).injective

end Burau4
