import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.Group.Int.Units

/-! The group-theoretic part of the simultaneous cap reduction. -/
namespace Burau4.SimultaneousCaps

open scoped commutatorElement

private theorem cyclic_normal_le_center
    {F : Type*} [Group F] [IsFreeGroup F] [IsMulTorsionFree F]
    (H : Subgroup F) [H.Normal] (hcyclic : IsCyclic H) :
    H ≤ Subgroup.center F := by
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyclic
  intro u hu
  have hu' : (⟨u, hu⟩ : H) ∈ Subgroup.zpowers a := by simp [ha]
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hu'
  have Hn : (a.val : F) ^ n = u := congrArg Subtype.val hn
  rw [← Hn]
  apply (Subgroup.center F).zpow_mem
  refine Subgroup.mem_center_iff.mpr fun x => ?_
  by_cases hx : x = 1
  · simp [hx]
  by_cases hne : (a.val : F) = 1
  · simp [hne]
  let f : MulAut H := MulAut.conjNormal x
  obtain ⟨i, hi⟩ : ∃ i : ℤ, a ^ i = f a := by
    apply Subgroup.mem_zpowers_iff.mp
    simp [ha]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, a ^ j = f.symm a := by
    apply Subgroup.mem_zpowers_iff.mp
    simp [ha]
  have hp : a ^ (i * j) = a := by
    rw [zpow_mul, hi, ← map_zpow, hj, MulEquiv.apply_symm_apply]
  have hi' : i = 1 ∨ i = -1 := by
    apply Int.eq_one_or_neg_one_of_mul_eq_one (v := j)
    have e : (a.val : F) ^ (i * j) = a.val ^ (1 : ℤ) := by
      simpa using congrArg Subtype.val hp
    exact IsMulTorsionFree.zpow_right_injective hne e
  have hf : f (f a) = a := by
    rcases hi' with h | h
    · have hfix : f a = a := by simpa [h] using hi.symm
      rw [hfix, hfix]
    · have hflip : f a = a⁻¹ := by simpa [h] using hi.symm
      rw [hflip, map_inv, hflip, inv_inv]
  have hpow : Commute (x ^ 2) a.val := by
    change x ^ 2 * a.val = a.val * x ^ 2
    have hf' : (MulAut.conjNormal (H := H) (x ^ 2)) a = a := by
      rw [map_pow, pow_two, MulAut.mul_apply]
      exact hf
    have e := congrArg Subtype.val hf'
    rw [MulAut.conjNormal_apply] at e
    exact mul_inv_eq_iff_eq_mul.mp e
  have hx2 : x ^ 2 ≠ 1 := by
    intro h
    have e : x ^ (2 : ℤ) = 1 := by simpa using h
    exact hx ((IsMulTorsionFree.zpow_eq_one_iff_left (by decide)).mp e)
  exact (IsFreeGroup.commute_trans ((Commute.refl x).pow_right 2) hpow hx2).eq

private theorem noncommuting_normal
    {F : Type*} [Group F] [IsFreeGroup F] [IsMulTorsionFree F]
    (hcenter : Subgroup.center F = ⊥)
    (H : Subgroup F) [H.Normal] (hne : H ≠ ⊥) :
    ∃ a ∈ H, ∃ b ∈ H, ¬ Commute a b := by
  by_contra! h
  have hcomm : IsMulCommutative H := ⟨⟨fun a b => Subtype.ext (h a a.property b b.property).eq⟩⟩
  have hfree : IsFreeGroup H := inferInstance
  have hcyclic := IsFreeGroup.isCyclic_iff_isMulCommutative.mpr hcomm
  exact hne (le_bot_iff.mp (hcenter ▸ cyclic_normal_le_center H hcyclic))

private theorem exists_commutator_mem
    {G : Type*} [Group G] (N K : Subgroup G) [N.Normal] [K.Normal]
    (n : G) (hn : n ∈ N) (hn' : n ≠ 1)
    (hcenter : Subgroup.centralizer (K : Set G) = ⊥) :
    ∃ g ∈ N ⊓ K, g ≠ 1 := by
  have hnot : n ∉ Subgroup.centralizer (K : Set G) := by simpa [hcenter]
  obtain ⟨k, hk, hnk⟩ : ∃ k ∈ K, ¬ Commute n k := by
    contrapose! hnot
    exact Subgroup.mem_centralizer_iff.mpr fun k hk => (hnot k hk).symm.eq
  have hc := Subgroup.commutator_mem_commutator hn hk
  exact ⟨⁅n, k⁆, ⟨Subgroup.commutator_le_left _ _ hc,
    Subgroup.commutator_le_right _ _ hc⟩, fun e => hnk (commutatorElement_eq_one_iff_commute.mp e)⟩

/-- Finite families of nontrivial normal subgroups have a common nontrivial
element inside a normal, centerless free subgroup with trivial centralizer. -/
theorem exists_mem_normal_intersection
    {G ι : Type*} [Group G] [DecidableEq ι] (K : Subgroup G) [K.Normal]
    [IsFreeGroup K] [IsMulTorsionFree K] (hK : K ≠ ⊥)
    (hcenterK : Subgroup.center K = ⊥)
    (hcentralizer : Subgroup.centralizer (K : Set G) = ⊥)
    (N : ι → Subgroup G) (hN : ∀ i, (N i).Normal) (hne : ∀ i, N i ≠ ⊥)
    (indices : Finset ι) :
    ∃ g ∈ K, g ≠ 1 ∧ ∀ i ∈ indices, g ∈ N i := by
  induction indices using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK
    exact ⟨g.val, g.property, fun h => hg (Subtype.ext h), by simp⟩
  | @insert i rest hi inductionHypothesis =>
    obtain ⟨g, hg, hg', hrest⟩ := inductionHypothesis
    let : (N i).Normal := hN i
    obtain ⟨n, hn⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (hne i)
    obtain ⟨u, hu, hu'⟩ := exists_commutator_mem (N i) K n.val n.property
      (fun h => hn (Subtype.ext h)) hcentralizer
    let M : Subgroup K := (N i).comap K.subtype
    have hM : M ≠ ⊥ := Subgroup.ne_bot_iff_exists_ne_one.mpr
      ⟨⟨⟨u, hu.2⟩, hu.1⟩, fun h => hu' (congrArg (fun v : M => (v.val.val : G)) h)⟩
    obtain ⟨a, ha, b, hb, hab⟩ := noncommuting_normal hcenterK M hM
    have hgfree : (⟨g, hg⟩ : K) ≠ 1 := fun h => hg' (congrArg Subtype.val h)
    obtain ⟨k, hk, hgk⟩ : ∃ k ∈ M, ¬ Commute (⟨g, hg⟩ : K) k := by
      by_contra! h
      exact hab (IsFreeGroup.commute_trans (h a ha).symm (h b hb) hgfree)
    have hsep : ¬ Commute g k.val := fun h => hgk (Subtype.ext h.eq)
    let v := ⁅g, k.val⁆
    have hv : v ≠ 1 := fun e => hsep (commutatorElement_eq_one_iff_commute.mp e)
    have hc : v ∈ ⁅K, N i⁆ := Subgroup.commutator_mem_commutator hg hk
    refine ⟨v, Subgroup.commutator_le_left _ _ hc, hv, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Subgroup.commutator_le_right _ _ hc
    · let : (N j).Normal := hN j
      exact Subgroup.commutator_le_left _ _
        (Subgroup.commutator_mem_commutator (hrest j hj) (Subgroup.mem_top k.val))

end Burau4.SimultaneousCaps
