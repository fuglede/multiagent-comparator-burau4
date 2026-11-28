import Statement.Fold
import Mathlib.GroupTheory.HNNExtension
import Mathlib.Tactic.Group

/-! The free folding group as an HNN extension of its rank-two vertex group. -/
namespace Burau4.FoldingHNN

abbrev F := FreeGroup Bool

def a : F := FreeGroup.of false
def c : F := FreeGroup.of true

abbrev aEdge : Subgroup F := Subgroup.zpowers a
abbrev cEdge : Subgroup F := Subgroup.zpowers c

private def swapGenerators : F ≃* F := FreeGroup.freeGroupCongr (Equiv.swap false true)

@[simp] private theorem swap_c : swapGenerators c = a := by
  simp [swapGenerators, a, c]

/-- The stable letter conjugates the second vertex generator to the first. -/
def edgeEquiv : cEdge ≃* aEdge :=
  (swapGenerators.subgroupMap cEdge).trans (MulEquiv.subgroupCongr (by
    rw [cEdge, MonoidHom.map_zpowers]
    simp))

private theorem edgeEquiv_val (x : cEdge) : (edgeEquiv x).val = swapGenerators x.val := by
  simp [edgeEquiv]

@[simp] theorem edgeEquiv_c :
    (edgeEquiv ⟨c, Subgroup.mem_zpowers c⟩).val = a := by
  simp [edgeEquiv_val]

abbrev Model := HNNExtension F cEdge aEdge edgeEquiv

abbrev vertex : F →* Model := HNNExtension.of

abbrev stable : Model := HNNExtension.t

/-- The embedding of the vertex group in the two-generator folding free group. -/
def vertexEmbedding : F →* F := FreeGroup.lift fun i => if i then c⁻¹ * a * c else a

@[simp] theorem vertexEmbedding_a : vertexEmbedding a = a := FreeGroup.lift_apply_of

@[simp] theorem vertexEmbedding_c : vertexEmbedding c = c⁻¹ * a * c := FreeGroup.lift_apply_of

private theorem fold_relation (x : cEdge) :
    c * vertexEmbedding x.val = vertexEmbedding (edgeEquiv x).val * c := by
  obtain ⟨n, hn⟩ := x.property
  rw [edgeEquiv_val, ← hn, map_zpow, map_zpow, swap_c, map_zpow, vertexEmbedding_c,
    vertexEmbedding_a]
  have hc : (c⁻¹ * a * c) ^ n = c⁻¹ * a ^ n * c := by
    simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj c⁻¹) a n).symm
  rw [hc]
  group

/-- Send the stable letter to the second folding generator. -/
def toFree : Model →* F := HNNExtension.lift vertexEmbedding c fold_relation

@[simp] theorem toFree_vertex (x : F) : toFree (vertex x) = vertexEmbedding x :=
  HNNExtension.lift_of _ _ _ _

@[simp] theorem toFree_stable : toFree stable = c := HNNExtension.lift_t _ _ _

/-- Recover the HNN generators from the two free folding generators. -/
def fromFree : F →* Model := FreeGroup.lift fun i => if i then stable else vertex a

@[simp] theorem fromFree_a : fromFree a = vertex a := FreeGroup.lift_apply_of
@[simp] theorem fromFree_c : fromFree c = stable := FreeGroup.lift_apply_of

private theorem from_to_on_c : stable⁻¹ * vertex a * stable = vertex c := by
  have h := HNNExtension.equiv_eq_conj (G := F) (φ := edgeEquiv)
    (⟨c, Subgroup.mem_zpowers c⟩ : cEdge)
  change vertex (edgeEquiv ⟨c, Subgroup.mem_zpowers c⟩).val = stable * vertex c * stable⁻¹ at h
  rw [edgeEquiv_c] at h
  rw [h]
  group

private theorem toFree_fromFree : toFree.comp fromFree = MonoidHom.id F := by
  apply FreeGroup.ext_hom
  intro i
  cases i
  · change toFree (fromFree a) = a
    simp
  · change toFree (fromFree c) = c
    simp

private theorem fromFree_toFree : fromFree.comp toFree = MonoidHom.id Model := by
  apply HNNExtension.hom_ext
  · apply FreeGroup.ext_hom
    intro i
    cases i
    · change fromFree (toFree (vertex a)) = vertex a
      simp
    · change fromFree (toFree (vertex c)) = vertex c
      simp [from_to_on_c]
  · change fromFree (toFree stable) = stable
    simp

/-- The HNN presentation is equivalent to the folding free group. -/
def equivFree : Model ≃* F where
  toFun := toFree
  invFun := fromFree
  left_inv x := DFunLike.congr_fun fromFree_toFree x
  right_inv x := DFunLike.congr_fun toFree_fromFree x
  map_mul' := map_mul toFree

/-- The rank-two HNN vertex subgroup injects into the folding free group. -/
theorem vertexEmbedding_injective : Function.Injective vertexEmbedding := by
  intro x y e
  have h : (vertex x : Model) = vertex y := equivFree.injective (show
    toFree (vertex x) = toFree (vertex y) by simpa using e)
  exact HNNExtension.of_injective edgeEquiv h

/-- Britton reduction detects a nonempty list of stable letters. -/
theorem nonvertex_of_nonempty (w : HNNExtension.NormalWord.ReducedWord F cEdge aEdge)
    (hne : w.toList ≠ []) : toFree (w.prod edgeEquiv) ∉ vertexEmbedding.range := by
  intro h
  apply hne
  apply HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range edgeEquiv w
  obtain ⟨v, hv⟩ := h
  refine ⟨v, equivFree.injective ?_⟩
  change toFree (vertex v) = toFree (w.prod edgeEquiv)
  simpa using hv

end Burau4.FoldingHNN
