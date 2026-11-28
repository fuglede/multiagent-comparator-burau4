import Proofs.HalfTurnTrace
import Proofs.FirstJetCollection
import Proofs.CubicProjection
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

/-! Simultaneous inversion on the lower central series of the folding group. -/
namespace Burau4.HalfTurnParity

open FirstJet (F layer central_mod_next)
open NormalizedReflectionFrame (invertGenerators)
open Subgroup
open scoped commutatorElement

private abbrev projection (n : ℕ) := QuotientGroup.mk' (layer (n+1))

private def parityImage {G : Type*} [Group G] (n : ℕ) (x : G) : G :=
  if n % 2 = 0 then x⁻¹ else x

private theorem parityImage_inv {G : Type*} [Group G] (n : ℕ) (x : G) :
    parityImage n x⁻¹ = (parityImage n x)⁻¹ := by
  unfold parityImage
  split <;> rfl

private theorem parityImage_succ {G : Type*} [Group G] (n : ℕ) (x : G) :
    parityImage (n+1) x = parityImage n x⁻¹ := by
  unfold parityImage
  split <;> split <;> first | omega | rfl | exact (inv_inv _).symm

private theorem parityImage_mul {G : Type*} [Group G] (n : ℕ) {x y : G}
    (h : Commute x y) : parityImage n (x*y) = parityImage n x * parityImage n y := by
  unfold parityImage
  split
  · rw [mul_inv_rev, h.inv_inv.eq]
  · rfl

private theorem map_parityImage {G H : Type*} [Group G] [Group H] (f : G →* H)
    (n : ℕ) (x : G) : f (parityImage n x) = parityImage n (f x) := by
  unfold parityImage
  split <;> simp

private def agrees (n : ℕ) : Subgroup F where
  carrier := {x | x ∈ layer n ∧
    projection n (invertGenerators x) = parityImage n (projection n x)}
  one_mem' := ⟨(layer n).one_mem, by simp [parityImage]⟩
  mul_mem' {x y} hx hy := by
    change _ ∧ projection n (invertGenerators x) = _ at hx
    change _ ∧ projection n (invertGenerators y) = _ at hy
    refine ⟨(layer n).mul_mem hx.1 hy.1, ?_⟩
    change projection n (invertGenerators (x*y)) = parityImage n (projection n (x*y))
    have hc : Commute (projection n x) (projection n y) :=
      ((mem_center_iff.mp (central_mod_next hx.1)) (projection n y)).symm
    rw [map_mul, map_mul, map_mul, hx.2, hy.2, parityImage_mul n hc]
  inv_mem' {x} hx := by
    change _ ∧ projection n (invertGenerators x) = _ at hx
    refine ⟨(layer n).inv_mem hx.1, ?_⟩
    change projection n (invertGenerators x⁻¹) = parityImage n (projection n x⁻¹)
    rw [map_inv, map_inv, map_inv, hx.2, parityImage_inv]

private theorem agrees_zero (x : F) : x ∈ agrees 0 := by
  have h : closure (Set.range (FreeGroup.of : Bool → F)) ≤ agrees 0 := by
    apply (closure_le _).2
    rintro _ ⟨i, rfl⟩
    change FreeGroup.of i ∈ layer 0 ∧ _
    refine ⟨mem_top _, ?_⟩
    change projection 0 (invertGenerators (FreeGroup.of i)) = _
    rw [show invertGenerators (FreeGroup.of i) = (FreeGroup.of i)⁻¹ from
      FreeGroup.lift_apply_of, map_inv]
    rfl
  rw [FreeGroup.closure_range_of] at h
  exact h (mem_top x)

private theorem inverse_mod_commutator (x : F) : invertGenerators x * x ∈ layer 1 := by
  have h := (agrees_zero x).2
  apply (QuotientGroup.eq_one_iff _).1
  change projection 0 (invertGenerators x * x) = 1
  rw [map_mul, h]
  exact inv_mul_cancel _

private theorem central_commutator_inv_left {G : Type*} [Group G] {x y : G}
    (hc : ⁅x,y⁆ ∈ center G) : ⁅x⁻¹,y⁆ = ⁅x,y⁆⁻¹ := by
  rw [commutatorElement_inv_left, ← commutatorElement_inv]
  have e := mem_center_iff.mp ((center G).inv_mem hc) x⁻¹
  rw [e, mul_assoc, inv_mul_cancel, mul_one]

private theorem central_factor_commutator_left {G : Type*} [Group G] {d x y : G}
    (hd : d ∈ center G) : ⁅d*x,y⁆ = ⁅x,y⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, (show ⁅d,y⁆ = 1 from
    commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.mp hd y).symm), mul_one]
  have e := mem_center_iff.mp hd ⁅x,y⁆
  rw [← e, mul_assoc, mul_inv_cancel, mul_one]

private theorem agrees_step (n : ℕ) (ih : layer n ≤ agrees n) :
    layer (n+1) ≤ agrees (n+1) := by
  change ⁅layer n, (⊤ : Subgroup F)⁆ ≤ _
  apply commutator_le.mpr
  intro x hx y _
  let p := projection (n+1)
  let Q := F ⧸ layer (n+2)
  have hin (z : F) : ⁅x,z⁆ ∈ layer (n+1) := commutator_mem_commutator hx (mem_top z)
  have hz (z : F) : ⁅p x,p z⁆ ∈ center Q := by
    rw [← map_commutatorElement]
    exact central_mod_next (hin z)
  let f : F →* center Q :=
    { toFun := fun z => ⟨⁅p x,p z⁆, hz z⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun v w => Subtype.ext (by
        change ⁅p x,p (v*w)⁆ = ⁅p x,p v⁆ * ⁅p x,p w⁆
        rw [map_mul, commutatorElement_mul_right_eq_mul_conj]
        have he : p v * ⁅p x,p w⁆ * (p v)⁻¹ = ⁅p x,p w⁆ := by
          rw [mem_center_iff.mp (hz w) (p v), mul_assoc, mul_inv_cancel, mul_one]
        simpa only [← mul_assoc] using congrArg (fun c => ⁅p x,p v⁆ * c) he) }
  have hy : ⁅p x,p (invertGenerators y)⁆ = ⁅p x,p y⁆⁻¹ := by
    have hm : invertGenerators y * y ∈ _root_.commutator F := by
      simpa only [layer, top_lowerCentralSeries_one] using inverse_mod_commutator y
    have hf : f (invertGenerators y * y) = 1 :=
      MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker f hm)
    rw [map_mul] at hf
    exact congrArg Subtype.val (mul_eq_one_iff_eq_inv.mp hf)
  let d := invertGenerators x * (parityImage n x)⁻¹
  have hd : d ∈ layer (n+1) := by
    apply (QuotientGroup.eq_one_iff _).1
    change projection n (invertGenerators x * (parityImage n x)⁻¹) = 1
    rw [map_mul, map_inv, map_parityImage]
    have he : projection n (invertGenerators x) = parityImage n (projection n x) :=
      (ih hx).2
    rw [he, mul_inv_cancel]
  have hdp : p d ∈ center Q := central_mod_next hd
  have hxp : p (invertGenerators x) = p d * parityImage n (p x) := by
    simp [d, map_parityImage, mul_assoc]
  refine ⟨hin y, ?_⟩
  change p (invertGenerators ⁅x,y⁆) = parityImage (n+1) (p ⁅x,y⁆)
  rw [map_commutatorElement, map_commutatorElement, map_commutatorElement,
    hxp, central_factor_commutator_left hdp, parityImage_succ, ← hy]
  by_cases h : n % 2 = 0
  · simpa only [parityImage, ite_eq_left h] using central_commutator_inv_left (hz (invertGenerators y))
  · simp only [parityImage, ite_eq_right h]

/-- Simultaneous inversion acts by the sign of the weight on each graded piece
of the lower central series. Mathlib's layer index is weight minus one. -/
theorem inversion_on_layer {n : ℕ} {x : F} (hx : x ∈ layer n) :
    (QuotientGroup.mk' (layer (n+1))) (invertGenerators x) =
      if n % 2 = 0 then ((QuotientGroup.mk' (layer (n+1))) x)⁻¹
      else (QuotientGroup.mk' (layer (n+1))) x := by
  have hs (k : ℕ) : layer k ≤ agrees k := by
    induction k with
    | zero => exact fun x _ => agrees_zero x
    | succ k hk => exact agrees_step k hk
  exact (hs n hx).2

private theorem inversion_involutive (w : F) : invertGenerators (invertGenerators w) = w := by
  have he : invertGenerators.comp invertGenerators = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro i
    change invertGenerators (invertGenerators (FreeGroup.of i)) = FreeGroup.of i
    simp only [invertGenerators, FreeGroup.lift_apply_of, map_inv, inv_inv]
  exact DFunLike.congr_fun he w

/-- The image of a half-turn in an odd graded piece equals its inverse.
Conjugacy under simultaneous inversion gives the other equality. -/
theorem odd_half_turn_class_sq {w : F} {n : ℕ} (hn : n % 2 = 0)
    (hw : w * invertGenerators w ∈ layer n) :
    (QuotientGroup.mk' (layer (n+1)) (w * invertGenerators w))^2 = 1 := by
  let u := w * invertGenerators w
  let q := projection n
  have hu : invertGenerators u = w⁻¹ * u * w := by
    rw [show invertGenerators u = invertGenerators w * w by
      rw [show u = w * invertGenerators w from rfl, map_mul, inversion_involutive]]
    dsimp [u]
    group
  have hc : q w * q u = q u * q w := mem_center_iff.mp (central_mod_next hw) (q w)
  have he : q (invertGenerators u) = q u := by
    rw [hu, map_mul, map_mul, map_inv, mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hp : q (invertGenerators u) = (q u)⁻¹ := by
    simpa only [hn, ite_true] using inversion_on_layer hw
  rw [pow_two, mul_eq_one_iff_eq_inv]
  exact he.symm.trans hp

/-- Every half-turn kernel word lies in the sixth lower central subgroup. -/
theorem half_turn_mem_sixth_of_kernel {w : F}
    (hk : rho (foldFree (w * invertGenerators w)) = 1) :
    w * invertGenerators w ∈ layer 5 := by
  let u := w * invertGenerators w
  have hu : u ∈ layer 4 :=
    SecondJet.quadratic_ker_le_fifth
      (CubicJet.quadratic_of_cubic_identity (CubicJet.integral_in_cubic_kernel hk))
  have hsq : (CubicJet.degreeFiveProjection u)^2 = 1 :=
    odd_half_turn_class_sq (by decide) hu
  obtain ⟨k, hkq, _⟩ := CubicJet.integral_class_congruences hk
  have hpow : (Multiplicative.ofAdd k)^2 = 1 := by
    apply CubicJet.blindGrading_injective
    rw [map_pow, map_one, ← hkq]
    exact hsq
  rw [pow_two] at hpow
  have hzero : k = 0 := by
    funext i
    have he := congrArg (fun x : Multiplicative (Fin 4 → ℤ) => x.toAdd i) hpow
    change k i + k i = 0 at he
    change k i = 0
    omega
  apply (QuotientGroup.eq_one_iff u).1
  change CubicJet.degreeFiveProjection (w * invertGenerators w) = 1
  rw [hkq, hzero]
  exact CubicJet.blindGrading.map_one

/-- It suffices to decide trace one on half-turns in the sixth lower
central subgroup. The trace itself forces this restriction. -/
theorem faithful_iff_trace_one_sixth :
    Faithful ↔ ∀ w : F, w * invertGenerators w ∈ layer 5 →
      (NormalizedReflectionFrame.odd w).val.trace = 1 → w * invertGenerators w = 1 := by
  rw [HalfTurnTrace.faithful_iff_trace_one]
  refine ⟨fun h w _ ht => h w ht, fun h w ht => h w ?_ ht⟩
  exact half_turn_mem_sixth_of_kernel ((HalfTurnTrace.trace_iff_kernel w).mp ht)

end Burau4.HalfTurnParity
