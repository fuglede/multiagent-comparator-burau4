import Proofs.TurnBound
import Proofs.FoldingHNN

/-! Transfer the Laurent eight-turn obstruction to arbitrary HNN spellings
in the folding subgroup of the four-strand braid group. -/
namespace Burau4.FoldingHNN
open TurnCollection
noncomputable section

private theorem vertex_step (v : F) {g : G} {n : ℕ} (h : Collected g n) :
    Collected (g * embed (vertexEmbedding v)) n := by
  suffices he : ∀ (v : F) (g : G), Collected g n →
      Collected (g * embed (vertexEmbedding v)) n ∧
      Collected (g * (embed (vertexEmbedding v))⁻¹) n from (he v g h).1
  intro x
  induction x using FreeGroup.induction_on with
  | one => intro g hg; simpa using hg
  | mul x y hx hy =>
    intro g hg
    rw [map_mul,map_mul,mul_inv_rev,← mul_assoc,← mul_assoc]
    exact ⟨(hy _ (hx g hg).1).1,(hx _ (hy g hg).2).2⟩
  | inv_of x hx =>
    intro g hg
    rw [map_inv,map_inv,inv_inv]
    exact (hx g hg).symm
  | of i =>
    intro g hg
    cases i
    · change Collected (g * TurnCollection.a) n ∧ Collected (g * TurnCollection.a⁻¹) n
      exact ⟨by simpa using hg.power 1,by simpa using hg.power (-1)⟩
    · have hS : S⁻¹ = S := (mul_eq_one_iff_eq_inv'.mp SS).symm
      have hE : edge⁻¹ = edge := (mul_eq_one_iff_eq_inv'.mp EE).symm
      have he : embed (vertexEmbedding c) = edge * TurnCollection.a⁻¹ * edge := by
        rw [vertexEmbedding_c,map_mul,map_mul,map_inv]
        change (embed (FreeGroup.of true))⁻¹ * TurnCollection.a *
          embed (FreeGroup.of true) = _
        rw [← SE,mul_inv_rev,hE,hS,← axis_inv]
        simp only [mul_assoc]
      change Collected (g * embed (vertexEmbedding c)) n ∧
        Collected (g * (embed (vertexEmbedding c))⁻¹) n
      rw [he,mul_inv_rev,mul_inv_rev,hE,inv_inv]
      constructor
      · simpa only [zpow_neg_one,mul_assoc] using (hg.edgeStep.power (-1)).edgeStep
      · simpa only [zpow_one,mul_assoc] using (hg.edgeStep.power 1).edgeStep

private theorem stable_step (s : ℤˣ) {g : G} {n : ℕ} (h : Collected g n) :
    Collected (g * embed (c ^ (s : ℤ))) (n+1) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simpa [c,← SE,mul_assoc] using h.cross.edgeStep
  · have hS : S⁻¹ = S := (mul_eq_one_iff_eq_inv'.mp SS).symm
    have hE : edge⁻¹ = edge := (mul_eq_one_iff_eq_inv'.mp EE).symm
    simpa [c,← SE,mul_inv_rev,hE,hS,mul_assoc] using h.edgeStep.cross

/-- Each pair records a signed stable letter followed by an arbitrary
vertex word. The displayed spelling need not be Britton-reduced. -/
def spell (v : F) (l : List (ℤˣ × F)) : F :=
  vertexEmbedding v * (l.map fun x => c ^ (x.1 : ℤ) * vertexEmbedding x.2).prod

theorem spell_collected (v : F) (l : List (ℤˣ × F)) :
    Collected (embed (spell v l)) l.length := by
  induction l using List.reverseRecOn with
  | nil => simpa [spell] using vertex_step v start
  | append_singleton l x ih =>
    simpa [spell,mul_assoc] using vertex_step x.2 (stable_step x.1 ih)

/-- Any nontrivial kernel word requires at least ten stable letters,
with arbitrary vertex group factors and either sign at each crossing. -/
theorem spell_length_ge_ten (v : F) (l : List (ℤˣ × F))
    (hk : rho (foldFree (spell v l)) = 1) (hne : spell v l ≠ 1) :
    10 ≤ l.length := by
  apply collected_bound (spell_collected v l)
  · rw [ReflectionWords.extendedFolded_inl]
    exact (NormalizedReflectionFrame.rho_eq_one_iff _).mp hk
  · exact fun h => hne (SemidirectProduct.inl_injective (h.trans (map_one embed).symm))

/-- Strengthens the stable-length lower bound of six in StableLetterBound. -/
theorem stable_length_ge_ten_of_kernel
    (w : HNNExtension.NormalWord.ReducedWord F cEdge aEdge)
    (hk : rho (foldFree (toFree (w.prod edgeEquiv))) = 1)
    (hne : toFree (w.prod edgeEquiv) ≠ 1) : 10 ≤ w.toList.length := by
  have he : toFree (w.prod edgeEquiv) = spell w.head w.toList := by
    simp [spell,HNNExtension.NormalWord.ReducedWord.prod,map_list_prod,List.map_map,
      Function.comp_def]
  rw [he] at hk hne
  exact spell_length_ge_ten _ _ hk hne

end
end Burau4.FoldingHNN
