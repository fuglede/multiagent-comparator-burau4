import Proofs.CompassBandPositive

/-! Recover a reduced list from a word on conjugates and from its matrix on the two central levels. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

theorem plain_inj {v w : Walk} (hv : FreeGroup.IsReduced v) (hw : FreeGroup.IsReduced w)
    (h : plain v = plain w) : v = w := by
  obtain ⟨p,rfl⟩ := label_onto v
  obtain ⟨q,rfl⟩ := label_onto w
  have he : Signal.embed (FreeGroup.mk p * (FreeGroup.mk q)⁻¹) =
      axisGen^(2*(count p).a-2*(count q).a) := by
    rw [map_mul,map_inv,plain_eq,plain_eq,h,mul_inv_rev,← mul_assoc,
      mul_inv_cancel_right,zpow_sub]
  have ha : A^(2*(count p).a-2*(count q).a) =
      action (FreeGroup.mk p * (FreeGroup.mk q)⁻¹) := by
    rw [action,MonoidHom.comp_apply,he,map_zpow]; rfl
  have hz : 2*(count p).a-2*(count q).a = 0 := drift_zero (by rw [ha]; exact fixed_action _)
  rw [hz,zpow_zero] at he
  have g := embed_injective (he.trans (map_one _).symm)
  rw [mul_inv_eq_one] at g
  have hg := congrArg FreeGroup.toWord g
  rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk,
    FreeGroup.isReduced_iff_reduce_eq.mp ((label_reduced p).mp hv),
    FreeGroup.isReduced_iff_reduce_eq.mp ((label_reduced q).mp hw)] at hg
  rw [hg]

def reverseSigns : Walk → Walk
  | [] => []
  | (i,d)::l => reverseSigns l ++ [(i,!d)]

theorem reverse_inside {v : Walk} (h : out v = []) : out (reverseSigns v) = [] := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,d⟩ := p
    rw [out] at h
    split at h
    next hi => rw [reverseSigns,out_append,ih h,out,ite_eq_left hi]; rfl
    next => contradiction

theorem Y_reverse (v : Walk) : Y (reverseSigns v) = (Y v)⁻¹ := by
  induction v with
  | nil => simp [Y,plain,reverseSigns]
  | cons p v ih =>
    obtain ⟨i,d⟩ := p
    rw [reverseSigns,Y_append,ih,Y_cons,Y_cons,mul_inv_rev,gen_inv]
    rw [show sign (!d) = -sign d by cases d <;> decide,
      show Y [] = 1 from map_one exchange,mul_one]

structure Central (v : Walk) : Prop where
  inside : out v = []
  reduced : FreeGroup.IsReduced v

theorem Central.unique {v w : Walk} (hv : Central v) (hw : Central w)
    (h : folded (Y v) = folded (Y w)) : v = w := by
  have ha : out (v ++ reverseSigns w) = [] := by
    rw [out_append,hv.inside,reverse_inside hw.inside]; rfl
  have he := inside_free ha (by rw [Y_append,Y_reverse,map_mul,map_inv,h,mul_inv_cancel])
  rw [Y_append,Y_reverse,mul_inv_eq_one] at he
  exact plain_inj hv.reduced hw.reduced (exchange_injective he)

end
end Burau4.Compass.Signal.Band
