import Proofs.CubicBasis
import Proofs.CubicProducts
import Proofs.CubicIndex
import Mathlib.Tactic.FinCases

/-! Identify the cubic kernel's image in the sixth lower-central quotient. -/
namespace Burau4.CubicJet

open FirstJet (F layer)
open SecondJet (wordFive basisFive basisFive_mem wordFiveProduct wordFiveProduct_mem_sixth_iff)
open Subgroup

private abbrev Q := F ⧸ layer 5
/-- The quotient map used to read degree-five classes. -/
abbrev degreeFiveProjection := QuotientGroup.mk' (layer 5)

private instance : CommGroup (center Q) := { (inferInstance : Group (center Q)) with
  mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.2 x) }

private def centralBasis (i : Fin 6) : center Q :=
  ⟨degreeFiveProjection (basisFive i), FirstJet.central_mod_next (basisFive_mem i)⟩

private def basisProduct : Multiplicative (Fin 6 → ℤ) →* center Q where
  toFun k := ∏ i, centralBasis i ^ k.toAdd i
  map_one' := by simp
  map_mul' p q := by
    change (∏ i, centralBasis i ^ (p.toAdd i + q.toAdd i)) =
      (∏ i, centralBasis i ^ p.toAdd i) * (∏ i, centralBasis i ^ q.toAdd i)
    simp only [zpow_add, Finset.prod_mul_distrib]

private def gradeMap : Multiplicative (Fin 6 → ℤ) →* Q :=
  (center Q).subtype.comp basisProduct

private theorem gradeMap_eq (k : Fin 6 → ℤ) :
    gradeMap (Multiplicative.ofAdd k) = degreeFiveProjection (wordFiveProduct k) := by
  simp [gradeMap, basisProduct, centralBasis, wordFiveProduct, List.ofFn_succ, Fin.prod_univ_succ]

private theorem gradeMap_injective : Function.Injective gradeMap := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro k hk
  change gradeMap (Multiplicative.ofAdd k.toAdd) = 1 at hk
  rw [gradeMap_eq] at hk
  have hm := (QuotientGroup.eq_one_iff (wordFiveProduct k.toAdd)).mp hk
  exact mem_bot.mpr (Multiplicative.toAdd.injective ((wordFiveProduct_mem_sixth_iff _).mp hm))

private def embed (k : Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![k 0, k 1, 2 * k 1, 2 * k 2, k 2, k 3]

private def embedHom : BlindCoordinates →* Multiplicative (Fin 6 → ℤ) where
  toFun k := Multiplicative.ofAdd (embed k.toAdd)
  map_one' := by decide
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    funext i
    change embed (p.toAdd+q.toAdd) i = embed p.toAdd i + embed q.toAdd i
    fin_cases i <;> simp [embed, Pi.add_apply] <;> omega

private theorem embedHom_injective : Function.Injective embedHom := by
  intro p q h
  apply Multiplicative.toAdd.injective
  funext i
  have eq : embed p.toAdd = embed q.toAdd := congrArg Multiplicative.toAdd h
  have e₀ := congrFun eq (0 : Fin 6)
  have e₁ := congrFun eq (1 : Fin 6)
  have e₂ := congrFun eq (4 : Fin 6)
  have e₃ := congrFun eq (5 : Fin 6)
  fin_cases i <;> first | exact e₀ | exact e₁ | exact e₂ | exact e₃

/-- The four quadratic-blind coordinate classes in the degree-five quotient. -/
def blindGrading : BlindCoordinates →* Q := gradeMap.comp embedHom

theorem blindGrading_injective : Function.Injective blindGrading :=
  gradeMap_injective.comp embedHom_injective

private def centralBlind : Fin 4 → center Q :=
  ![centralBasis 0,
    centralBasis 2 ^ (2 : ℤ) * centralBasis 1,
    centralBasis 4 * centralBasis 3 ^ (2 : ℤ),
    centralBasis 5]

private theorem centralBlind_eq (i : Fin 4) :
    (centralBlind i).val = degreeFiveProjection (blindWord i) := by
  fin_cases i <;>
    simp [centralBlind, centralBasis, blindWord, basisFive]

private theorem blindProduct_eq (k : Fin 4 → ℤ) :
    degreeFiveProjection (blindProduct k) = blindGrading (Multiplicative.ofAdd k) := by
  have h₀ : degreeFiveProjection (blindProduct k) =
      ((List.ofFn fun i => centralBlind i ^ k i).prod : center Q).val := by
    simp [blindProduct, centralBlind_eq, List.ofFn_succ]
  rw [h₀]
  change ((List.ofFn fun i => centralBlind i ^ k i).prod : center Q).val =
    (basisProduct (Multiplicative.ofAdd (embed k))).val
  apply congrArg Subtype.val
  simp [centralBlind, List.ofFn_succ, basisProduct, Fin.prod_univ_succ, embed, mul_zpow]
  have pow_two_zpow (a : center Q) (n : ℤ) : (a ^ (2 : ℕ)) ^ n = a ^ (2 * n) := by
    exact (zpow_mul a (2 : ℤ) n).symm
  rw [pow_two_zpow, pow_two_zpow]
  let b₁ := centralBasis 1 ^ k 1
  let b₂ := centralBasis 2 ^ (2 * k 1)
  let b₃ := centralBasis 3 ^ (2 * k 2)
  let b₄ := centralBasis 4 ^ k 2
  let b₅ := centralBasis 5 ^ k 3
  change (b₂ * b₁) * ((b₄ * b₃) * b₅) = b₁ * (b₂ * (b₃ * (b₄ * b₅)))
  ac_rfl

private theorem collect_product_mod (k : Fin 4 → ℤ) :
    degreeFiveProjection (wordFiveProduct (embed k)) = degreeFiveProjection (blindProduct k) := by
  rw [blindProduct_eq, ← gradeMap_eq]
  rfl

theorem blindProduct_in_fifth (k : Fin 4 → ℤ) : blindProduct k ∈ layer 4 := by
  have hb (i : Fin 4) : blindWord i ∈ layer 4 := by
    have h (x : (Bool × Bool) × Bool) : wordFive x ∈ layer 4 :=
      SecondJet.generate_five ▸ subset_normalClosure (Set.mem_range_self x)
    fin_cases i
    · exact h _
    · exact mul_mem (pow_mem (h _) _) (h _)
    · exact mul_mem (h _) (pow_mem (h _) _)
    · exact h _
  unfold blindProduct
  refine list_prod_mem ?_
  rw [List.forall_mem_ofFn_iff]
  intro i
  exact zpow_mem (hb i) _

private theorem project_eq_one {w : F} (hw : w ∈ layer 5) : degreeFiveProjection w = 1 :=
  (QuotientGroup.eq_one_iff w).mpr hw

private theorem relative_mem (x y : F) (h : degreeFiveProjection x = degreeFiveProjection y) :
    x⁻¹ * y ∈ layer 5 := by
  apply (QuotientGroup.eq_one_iff _).mp
  change degreeFiveProjection (x⁻¹ * y) = 1
  rw [map_mul, map_inv, h, inv_mul_cancel]

private theorem quadratic_eq_of_project_eq {x y : F} (h : degreeFiveProjection x = degreeFiveProjection y) :
    SecondJet.jet x = SecondJet.jet y := by
  have he : SecondJet.jet (x⁻¹ * y) = 1 := SecondJet.kills_sixth (relative_mem x y h)
  rw [map_mul, map_inv] at he
  exact inv_mul_eq_one.mp he

private theorem projected_basis_coordinates {w : F} (h : SecondJet.jet w = 1) :
    ∃ k : Fin 4 → ℤ, degreeFiveProjection w = blindGrading (Multiplicative.ofAdd k) := by
  obtain ⟨m,z,hz,hw⟩ := SecondJet.collect_five (SecondJet.quadratic_ker_le_fifth h)
  have hquad : SecondJet.jet (wordFiveProduct m) = 1 := by
    rw [hw, map_mul, show SecondJet.jet z = 1 from SecondJet.kills_sixth hz, mul_one] at h
    exact h
  have hpair := (SecondJet.quadratic_product_eq_one_iff m).1 hquad
  let k : Fin 4 → ℤ := ![m 0,m 1,m 4,m 5]
  have hm : m = embed k := by
    funext i
    fin_cases i <;> simp [k, embed, hpair.1, hpair.2]
  refine ⟨k, ?_⟩
  rw [hw, map_mul, project_eq_one hz, mul_one, hm,
    collect_product_mod, blindProduct_eq]

/-- The image of the quadratic kernel is the four-dimensional
quadratic-blind coordinate subgroup. -/
theorem quadratic_projection : SecondJet.jet.ker.map degreeFiveProjection = blindGrading.range := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨k,hk⟩ := projected_basis_coordinates hw
    exact ⟨Multiplicative.ofAdd k, hk.symm⟩
  · rintro ⟨k,rfl⟩
    refine ⟨blindProduct k.toAdd, ?_, blindProduct_eq _⟩
    change SecondJet.jet (blindProduct k.toAdd) = 1
    rw [← quadratic_eq_of_project_eq (collect_product_mod k.toAdd)]
    apply (SecondJet.quadratic_product_eq_one_iff _).2
    simp [embed]

private theorem blind_correctable (k : Fin 4 → ℤ) :
    jet (blindProduct k) ∈ correction.range ↔
      Multiplicative.ofAdd k ∈ congruenceLattice := by
  rw [jet_blindProduct, congruences, mem_congruenceLattice]

private theorem cubic_lift_iff (k : Fin 4 → ℤ) :
    (∃ w : F, jet w = 1 ∧ degreeFiveProjection w = degreeFiveProjection (blindProduct k)) ↔
      Multiplicative.ofAdd k ∈ congruenceLattice := by
  rw [← blind_correctable]
  constructor
  · rintro ⟨w,hw,hq⟩
    have hr := relative_mem (blindProduct k) w hq.symm
    have h := show jet ((blindProduct k)⁻¹ * w) ∈ correction.range from
      sixth_image ▸ ⟨_,hr,rfl⟩
    rw [map_mul, map_inv, hw, mul_one] at h
    simpa using (correction.range.inv_mem h)
  · intro h
    rw [← sixth_image] at h
    obtain ⟨r,hr,he⟩ := h
    refine ⟨blindProduct k * r⁻¹, ?_, ?_⟩
    · rw [map_mul, map_inv, he, mul_inv_cancel]
    · rw [map_mul, map_inv, project_eq_one hr, inv_one, mul_one]

/-- The cubic projection consists exactly of the specified congruence classes
in the four integral quadratic-blind coordinates. -/
theorem cubic_projection : jet.ker.map degreeFiveProjection = congruenceLattice.map blindGrading := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨k,hk⟩ := projected_basis_coordinates (quadratic_of_cubic_identity hw)
    refine ⟨Multiplicative.ofAdd k, (cubic_lift_iff k).1
      ⟨w, hw, hk.trans (blindProduct_eq k).symm⟩, hk.symm⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨w,hw,hq⟩ := (cubic_lift_iff k.toAdd).2 hk
    exact ⟨w, hw, hq.trans (blindProduct_eq k.toAdd)⟩

/-- The cubic projection has index seventy-two in the quadratic projection. -/
theorem cubic_projection_index :
    (jet.ker.map degreeFiveProjection).relIndex (SecondJet.jet.ker.map degreeFiveProjection) = 72 := by
  have hrange : blindGrading.range = (⊤ : Subgroup BlindCoordinates).map blindGrading := by
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨k, mem_top _, rfl⟩
    · rintro ⟨k,_,rfl⟩
      exact ⟨k, rfl⟩
  rw [cubic_projection, quadratic_projection, hrange,
    Subgroup.relIndex_map_map_of_injective _ _ blindGrading_injective,
    Subgroup.relIndex_top_right, congruenceLattice_index]

/-- An integral Burau kernel word has a degree-five class in the index-72 lattice. -/
theorem integral_class_congruences {w : F} (hw : rho (foldFree w) = 1) :
    ∃ k : Fin 4 → ℤ, degreeFiveProjection w = blindGrading (Multiplicative.ofAdd k) ∧
      6 ∣ k 0 ∧ 6 ∣ k 3 ∧ 2 ∣ (k 1 - k 2) := by
  have h : degreeFiveProjection w ∈ jet.ker.map degreeFiveProjection := ⟨w, integral_in_cubic_kernel hw, rfl⟩
  rw [cubic_projection] at h
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k.toAdd, he.symm, (mem_congruenceLattice _).1 hk⟩

theorem witness_not_sixth : witness ∉ layer 5 := by
  let k : Fin 4 → ℤ := ![6,0,0,0]
  have hq : degreeFiveProjection witness = blindGrading (Multiplicative.ofAdd k) := by
    rw [witness, map_mul, map_pow, map_inv,
      project_eq_one (correctionBasis_mem 0), inv_one, mul_one,
      ← blindProduct_eq k]
    simp [blindProduct, List.ofFn_succ, k]
  intro h
  have hz : blindGrading (Multiplicative.ofAdd k) = blindGrading 1 :=
    hq.symm.trans ((project_eq_one h).trans blindGrading.map_one.symm)
  have hk := congrArg (fun e : BlindCoordinates => e.toAdd 0) (blindGrading_injective hz)
  norm_num [k] at hk

end Burau4.CubicJet
