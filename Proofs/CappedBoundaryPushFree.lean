import Proofs.CappedBoundaryPush
import Mathlib.GroupTheory.FreeGroup.Center

/-! Freeness of the complementary triple twists, via the Artin action on the
free group obtained by imposing the boundary relation. -/
namespace Burau4.CappedBoundaryPush

open Gen

private abbrev F := FreeGroup (Fin 3)
local notation "x" => (FreeGroup.of (0 : Fin 3))
local notation "y" => (FreeGroup.of (1 : Fin 3))
local notation "z" => (FreeGroup.of (2 : Fin 3))
local notation "X" => sigma s1
local notation "Y" => sigma s2
local notation "Z" => sigma s3
local notation "C" => MulAut.conj

private def subst (a b c : F) : F →* F := FreeGroup.lift (![a, b, c] : Fin 3 → F)

@[simp] private theorem subst_x (a b c : F) : subst a b c x = a := by simp [subst]
@[simp] private theorem subst_y (a b c : F) : subst a b c y = b := by simp [subst]
@[simp] private theorem subst_z (a b c : F) : subst a b c z = c := by simp [subst]

private theorem subst_ext {f g : F →* F} (h₁ : f x = g x) (h₂ : f y = g y) (h₃ : f z = g z) :
    f = g := FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> assumption

private theorem auto_ext {f g : MulAut F} (h₁ : f x = g x) (h₂ : f y = g y) (h₃ : f z = g z) :
    f = g := MulEquiv.toMonoidHom_injective (subst_ext h₁ h₂ h₃)

private def auto (f g : F →* F) (hf : f.comp g = MonoidHom.id F) (hg : g.comp f = MonoidHom.id F) :
    MulAut F where
  toFun := f
  invFun := g
  left_inv v := DFunLike.congr_fun hg v
  right_inv v := DFunLike.congr_fun hf v
  map_mul' := f.map_mul

@[simp] private theorem auto_apply (f g : F →* F) (hf hg) (v : F) : auto f g hf hg v = f v := rfl
@[simp] private theorem auto_inv_apply (f g : F →* F) (hf hg) (v : F) :
    (auto f g hf hg)⁻¹ v = g v := rfl

@[simp] private theorem auto_symm_apply (f g : F →* F) (hf hg) (v : F) :
    (auto f g hf hg).symm v = g v := rfl

private def sx : MulAut F := auto (subst (x * y * x⁻¹) x z) (subst y (y⁻¹ * x * y) z)
  (by apply subst_ext <;> simp <;> group) (by apply subst_ext <;> simp <;> group)

private def sy : MulAut F := auto (subst x (y * z * y⁻¹) y) (subst x z (z⁻¹ * y * z))
  (by apply subst_ext <;> simp <;> group) (by apply subst_ext <;> simp <;> group)

private def sz : MulAut F := auto (subst x y (y⁻¹ * x⁻¹ * z⁻¹)) (subst x y (z⁻¹ * y⁻¹ * x⁻¹))
  (by apply subst_ext <;> simp <;> group) (by apply subst_ext <;> simp)

private def actionGen : Gen → MulAut F
  | s1 => sx
  | s2 => sy
  | s3 => sz

-- The fourth meridian is (x * y * z)⁻¹. The three maps above are the
-- usual adjacent Artin substitutions after eliminating that meridian.
private def action : Braid →* MulAut F := lift actionGen
  (by apply auto_ext <;> simp [actionGen, MulAut.mul_apply, sx, sy] <;> group)
  (by apply auto_ext <;> simp [actionGen, MulAut.mul_apply, sy, sz] <;> group)
  (by apply auto_ext <;> simp [actionGen, MulAut.mul_apply, sx, sz])

@[simp] private theorem action_X : action X = sx := by simp [action, actionGen]
@[simp] private theorem action_Y : action Y = sy := by simp [action, actionGen]
@[simp] private theorem action_Z : action Z = sz := by simp [action, actionGen]

private theorem action_last : action ((X * Y) ^ 3) = C (x * y * z) := by
  apply auto_ext <;>
    simp [pow_succ, MulAut.mul_apply, MulAut.conj_apply, sx, sy] <;> group

private theorem transport_conj (f : MulAut F) (w : F) : f⁻¹ * C w * f = C (f⁻¹ w) := by
  ext v
  simp [MulAut.mul_apply, MulAut.conj_apply]

private def reversedMeridian : Fin 3 → F := ![x⁻¹, x * y⁻¹ * x⁻¹, x * y * z⁻¹ * y⁻¹ * x⁻¹]

private theorem action_twist (i : Fin 3) : action (tripleTwist i) = C (reversedMeridian i) := by
  rw [tripleTwist_eq_conjugate, map_mul, map_mul, map_inv, action_last, transport_conj]
  congr 1
  fin_cases i <;>
    simp [bridge, reversedMeridian, mul_inv_rev, MulAut.mul_apply, sx, sy, sz] <;> group

private def reverseMeridians : F →* F := FreeGroup.lift reversedMeridian

private theorem reverseMeridians_involutive : Function.Involutive reverseMeridians := by
  have h : reverseMeridians.comp reverseMeridians = MonoidHom.id F := by
    apply subst_ext <;> simp [reverseMeridians, reversedMeridian] <;> group
  exact DFunLike.congr_fun h

private theorem inner_injective : Function.Injective (MulAut.conj : F →* MulAut F) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro w hw
  have ho : C w = 1 := hw
  have hcenter : w ∈ Subgroup.center F := by
    apply Subgroup.mem_center_iff.mpr
    intro v
    have he : w * v * w⁻¹ = v := DFunLike.congr_fun ho v
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  simpa only [FreeGroup.center_eq_bot_of_nontrivial] using hcenter

/-- Evaluate a word on the three complementary triple twists. -/
def pushFree : F →* Braid := FreeGroup.lift tripleTwist

/-- The Artin action detects every nontrivial word on these three twists. -/
theorem pushFree_injective : Function.Injective pushFree := by
  have h : action.comp pushFree = (MulAut.conj : F →* MulAut F).comp reverseMeridians := by
    apply FreeGroup.ext_hom
    intro i
    simpa [pushFree, reverseMeridians] using action_twist i
  intro u v hu
  apply reverseMeridians_involutive.injective
  apply inner_injective
  change ((MulAut.conj : F →* MulAut F).comp reverseMeridians) u =
    ((MulAut.conj : F →* MulAut F).comp reverseMeridians) v
  rw [← h]
  exact congrArg action hu

/-- A nonempty reduced word with identity matrix yields integral unfaithfulness. -/
theorem unfaithful_of_push_word {w : F} (hw : w ≠ 1) (h : rho (pushFree w) = 1) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 :=
  ⟨pushFree w, fun e => hw (pushFree_injective (e.trans (map_one pushFree).symm)), h⟩

/-- The three Laurent matrices decide integral four-strand faithfulness. -/
theorem faithful_iff_free_push : Faithful ↔ Function.Injective (rho.comp pushFree) := by
  refine ⟨fun h => h.comp pushFree_injective, fun h => faithful_iff_injOn_pushes.mpr ?_⟩
  have hr : pushFree.range = pushes := FreeGroup.range_lift_eq_closure
  intro u hu v hv he
  have hu' : u ∈ pushFree.range := hr.symm ▸ hu
  have hv' : v ∈ pushFree.range := hr.symm ▸ hv
  obtain ⟨w, rfl⟩ := hu'
  obtain ⟨s, rfl⟩ := hv'
  exact congrArg pushFree (h he)

end Burau4.CappedBoundaryPush
