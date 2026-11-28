import Proofs.FoldingHNN
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The Bass–Serre graph of the folded generators, in left-coset coordinates. -/
namespace Burau4.FoldingHNN

open SimpleGraph
open scoped Pointwise

abbrev H : Subgroup F := vertexEmbedding.range
abbrev Coset := F ⧸ H

abbrev coset (w : F) : Coset := QuotientGroup.mk w

private abbrev b : F := c

private theorem a_mem_H : a ∈ H := ⟨a, vertexEmbedding_a⟩

private def bExponent : F →* Multiplicative ℤ := FreeGroup.lift fun i =>
  Multiplicative.ofAdd (if i then 1 else 0)

private theorem bExponent_vertex : bExponent.comp vertexEmbedding = 1 := by
  apply FreeGroup.ext_hom
  intro i
  cases i
  · change bExponent (vertexEmbedding a) = 1
    rw [vertexEmbedding_a]
    simp [bExponent, a]
  · change bExponent (vertexEmbedding c) = 1
    rw [vertexEmbedding_c]
    simp [bExponent, a, c]

theorem b_not_mem_H : b ∉ H := by
  rintro ⟨w, hw⟩
  have he : bExponent b = 1 := by
    rw [← hw]
    exact DFunLike.congr_fun bExponent_vertex w
  have h := congrArg Multiplicative.toAdd he
  change (1 : ℤ) = 0 at h
  omega

private theorem base_eq_of_mem {w : F} (hw : w ∈ H) : coset 1 = coset w := by
  apply QuotientGroup.eq.mpr
  simpa using hw

/-- Adjacent left cosets have representatives `g` and `g*b`. -/
def stableLetterGraph (K : Subgroup F) (hb : b ∉ K) : SimpleGraph (F ⧸ K) where
  Adj x y := ∃ g : F, (x = (g : F ⧸ K) ∧ y = ((g*b : F) : F ⧸ K)) ∨
    (x = ((g*b : F) : F ⧸ K) ∧ y = (g : F ⧸ K))
  symm := ⟨by rintro x y ⟨g, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
              · exact ⟨g, Or.inr ⟨hy, hx⟩⟩
              · exact ⟨g, Or.inl ⟨hy, hx⟩⟩⟩
  loopless := ⟨by
    rintro x ⟨g, h|h⟩
    · have eq : (g : F ⧸ K) = ((g*b : F) : F ⧸ K) := h.1.symm.trans h.2
      exact hb (by simpa using QuotientGroup.eq.mp eq)
    · have eq : (g : F ⧸ K) = ((g*b : F) : F ⧸ K) := h.2.symm.trans h.1
      exact hb (by simpa using QuotientGroup.eq.mp eq)⟩

abbrev cosetGraph : SimpleGraph Coset := stableLetterGraph H b_not_mem_H

theorem smul_coset (g w : F) : g • coset w = coset (g*w) := rfl

def translateCoset (g : F) : cosetGraph →g cosetGraph where
  toFun w := g • w
  map_rel' := by
    rintro x y ⟨u, ⟨hx,hy⟩|⟨hx,hy⟩⟩
    · exact ⟨g*u, Or.inl ⟨by simp [hx], by simp [hy, mul_assoc]⟩⟩
    · exact ⟨g*u, Or.inr ⟨by simp [hx, mul_assoc], by simp [hy]⟩⟩

private theorem reachable_of_word (w : F) : cosetGraph.Reachable (coset 1) (coset w) := by
  induction w using FreeGroup.induction_on with
  | one => exact Reachable.rfl
  | of i =>
    cases i
    · rw [show FreeGroup.of false = a from rfl, ← base_eq_of_mem a_mem_H]
    · apply Adj.reachable
      exact ⟨1, Or.inl ⟨rfl, by simp [b, c, coset]⟩⟩
  | inv_of i _ =>
    cases i
    · rw [show FreeGroup.of false = a from rfl, ← base_eq_of_mem (H.inv_mem a_mem_H)]
    · apply Adj.reachable
      exact ⟨b⁻¹, Or.inr ⟨by simp [coset], rfl⟩⟩
  | mul u v hu hv =>
    refine hu.trans ?_
    have e := hv.map (translateCoset u)
    change cosetGraph.Reachable (u • coset 1) (u • coset v) at e
    simpa [smul_coset] using e

/-- Every pair of left cosets is connected by stable-letter edges. -/
theorem cosetGraph_connected : cosetGraph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := cosetGraph)).mpr
  refine ⟨coset 1, ?_⟩
  intro v
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective v
  exact reachable_of_word w

/-- The neighbors of the base coset are precisely the two stable-letter
translates of the vertex subgroup. -/
theorem cosetGraph_adj_base (v : Coset) : cosetGraph.Adj (coset 1) v ↔
    ∃ h ∈ H, v = coset (h*b) ∨ v = coset (h*b⁻¹) := by
  constructor
  · rintro ⟨g, ⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
    · have hg : g ∈ H := by simpa using QuotientGroup.eq.mp h₁
      exact ⟨g, hg, Or.inl h₂⟩
    · have hg : g*b ∈ H := by simpa using QuotientGroup.eq.mp h₁
      exact ⟨g*b, hg, Or.inr (by simpa [coset] using h₂)⟩
  · rintro ⟨h, hh, h₁|h₁⟩
    · exact ⟨h, Or.inl ⟨base_eq_of_mem hh, h₁⟩⟩
    · exact ⟨h*b⁻¹, Or.inr ⟨by simpa [coset] using base_eq_of_mem hh, h₁⟩⟩

end Burau4.FoldingHNN
