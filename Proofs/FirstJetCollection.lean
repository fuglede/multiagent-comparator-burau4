import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Collection through weight three for the free group on two generators. -/
namespace Burau4.FirstJet

open scoped commutatorElement
open Subgroup

abbrev F := FreeGroup Bool
abbrev a : F := FreeGroup.of false
abbrev b : F := FreeGroup.of true
abbrev c : F := ⁅a,b⁆
abbrev d : F := ⁅c,a⁆
abbrev e : F := ⁅c,b⁆

/-- Mathlib indexes the lower central series starting at zero. Thus `layer 3`
is the fourth lower central subgroup in the usual group-theory numbering. -/
def layer (i : ℕ) : Subgroup F := (⊤ : Subgroup F).lowerCentralSeries i

instance layerNormal (i : ℕ) : (layer i).Normal := by unfold layer; infer_instance

private theorem ab_generate : closure ({a,b} : Set F) = ⊤ := by
  rw [← FreeGroup.closure_range_of Bool]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨y,rfl⟩
    cases y <;> simp

private theorem ab_normal_generate : normalClosure ({a,b} : Set F) = ⊤ :=
  top_unique (ab_generate ▸ closure_le_normalClosure)

/-- A normal subgroup becomes central in a quotient if each of its normal
generators commutes there with the two generators of the ambient group. -/
theorem commutator_le_of_generators {S : Set F} {N : Subgroup F} [N.Normal]
    (h : ∀ s ∈ S, ∀ g ∈ ({a,b} : Set F), ⁅s,g⁆ ∈ N) :
    ⁅normalClosure S, (⊤ : Subgroup F)⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have cent : normalClosure S ≤ (center (F ⧸ N)).comap q := by
    apply normalClosure_le_normal
    intro s hs
    apply mem_center_iff.mpr
    intro z
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective N z
    have ht : t ∈ (centralizer {q s}).comap q := by
      have : closure ({a,b} : Set F) ≤ (centralizer {q s}).comap q := by
        apply (Subgroup.closure_le _).mpr
        intro g hg
        apply mem_centralizer_singleton_iff.mpr
        symm
        apply commutatorElement_eq_one_iff_mul_comm.mp
        rw [← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).mpr (h s hs g hg)
      exact this (ab_generate ▸ mem_top _)
    exact (mem_centralizer_singleton_iff.mp (show q t ∈ centralizer {q s} from ht))
  apply commutator_le.mpr
  intro s hs g _
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅s,g⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.mp (cent hs) (q g)).symm

private theorem in_next {i : ℕ} {s : F} (hs : s ∈ layer i) (g : F) : ⁅s,g⁆ ∈ layer (i+1) :=
  commutator_mem_commutator hs (mem_top g)

theorem layer_one : layer 1 = normalClosure {c} := by
  apply le_antisymm
  · change ⁅(⊤ : Subgroup F), (⊤ : Subgroup F)⁆ ≤ _
    nth_rw 1 [← ab_normal_generate]
    apply commutator_le_of_generators
    intro s hs g hg
    rcases (show s = a ∨ s = b by simpa using hs) with rfl | rfl <;>
      rcases (show g = a ∨ g = b by simpa using hg) with rfl | rfl
    · simp
    · exact subset_normalClosure (Set.mem_singleton c)
    · rw [← commutatorElement_inv]
      exact inv_mem (subset_normalClosure (Set.mem_singleton c))
    · simp
  · apply normalClosure_le_normal
    rintro _ (rfl : _ = c)
    exact in_next (i := 0) (mem_top _) _

theorem layer_two : layer 2 = normalClosure {d,e} := by
  apply le_antisymm
  · change ⁅layer 1, (⊤ : Subgroup F)⁆ ≤ _
    rw [layer_one]
    apply commutator_le_of_generators
    rintro _ (rfl : _ = c) g hg
    rcases (show g = a ∨ g = b by simpa using hg) with rfl | rfl <;>
      apply subset_normalClosure <;> simp
  · apply normalClosure_le_normal
    intro g hg
    have hc : c ∈ layer 1 := in_next (i := 0) (mem_top _) _
    rcases (show g = d ∨ g = e by simpa using hg) with rfl | rfl <;> exact in_next hc _

/-- Weight-four commutators with both generators suffice for killing the
fourth lower central subgroup. -/
theorem layer_three_le {N : Subgroup F} [N.Normal]
    (hda : ⁅d,a⁆ ∈ N) (hdb : ⁅d,b⁆ ∈ N) (hea : ⁅e,a⁆ ∈ N) (heb : ⁅e,b⁆ ∈ N) :
    layer 3 ≤ N := by
  change ⁅layer 2, (⊤ : Subgroup F)⁆ ≤ _
  rw [layer_two]
  apply commutator_le_of_generators
  intro s hs g hg
  rcases (show s = d ∨ s = e by simpa using hs) with rfl | rfl <;>
    rcases (show g = a ∨ g = b by simpa using hg) with rfl | rfl <;> assumption

theorem central_mod_next {i : ℕ} {x : F} (hx : x ∈ layer i) :
    QuotientGroup.mk' (layer (i+1)) x ∈ center (F ⧸ layer (i+1)) := by
  apply mem_center_iff.mpr
  intro z
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (layer (i+1)) z
  symm
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (in_next hx t)

private theorem normal_of_central {G : Type*} [Group G] {H : Subgroup G}
    (h : H ≤ center G) : H.Normal :=
  ⟨fun x hx g => by simpa [(mem_center_iff.mp (h hx) g)] using hx⟩

/-- Modulo the next layer, the normal generators give ordinary integral powers. -/
private theorem split_layer {i : ℕ} {u v x : F} (hu : u ∈ layer i) (hv : v ∈ layer i)
    (hx : x ∈ normalClosure {u,v}) :
    ∃ (m n : ℤ) (z : F), z ∈ layer (i+1) ∧ x = u^m * v^n * z := by
  let q := QuotientGroup.mk' (layer (i+1))
  let U := zpowers (q u)
  let V := zpowers (q v)
  have hU : U ≤ center _ := zpowers_le_of_mem (central_mod_next hu)
  have hV : V ≤ center _ := zpowers_le_of_mem (central_mod_next hv)
  let : V.Normal := normal_of_central hV
  let : (U ⊔ V).Normal := normal_of_central (sup_le hU hV)
  have hh : normalClosure {u,v} ≤ (U ⊔ V).comap q := by
    apply normalClosure_le_normal
    intro g hg
    rcases (show g = u ∨ g = v by simpa using hg) with rfl | rfl
    · exact mem_sup_left (mem_zpowers _)
    · exact mem_sup_right (mem_zpowers _)
  obtain ⟨_,⟨m,rfl⟩,_,⟨n,rfl⟩,heq⟩ := mem_sup_of_normal_right.mp
    (show q x ∈ U ⊔ V from hh hx)
  refine ⟨m,n,(u^m*v^n)⁻¹*x,?_,by simp [mul_assoc]⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change q ((u^m*v^n)⁻¹*x) = 1
  simp only [map_mul,map_inv,map_zpow,heq,inv_mul_cancel]

/-- Every two-generator word is a product of five basic commutator powers
and a remainder of weight at least four. -/
theorem collect (w : F) :
    ∃ (m n k u v : ℤ) (z : F), z ∈ layer 3 ∧
      w = a^m * b^n * (c^k * (d^u * e^v * z)) := by
  have hw : w ∈ normalClosure ({a,b} : Set F) := ab_normal_generate ▸ mem_top w
  obtain ⟨m,n,r,hr,h₀⟩ := split_layer (i := 0) (mem_top a) (mem_top b) hw
  have hc : c ∈ layer 1 := in_next (i := 0) (mem_top _) _
  rw [layer_one] at hr
  have hr' : r ∈ normalClosure ({c,c} : Set F) := by simpa using hr
  obtain ⟨j,l,s,hs,h₁⟩ := split_layer hc hc hr'
  rw [layer_two] at hs
  obtain ⟨u,v,z,hz,h₂⟩ := split_layer (in_next hc a) (in_next hc b) hs
  exact ⟨m,n,j+l,u,v,z,hz,by rw [h₀,h₁,h₂,zpow_add]⟩

end Burau4.FirstJet
