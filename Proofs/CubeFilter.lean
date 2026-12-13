import Proofs.CubeKernel
import Proofs.TurnCounts

/-! A braid-level reduction combining the cover tests with the lower
bounds on occurrences, in every basis reached by Nielsen moves. -/
namespace Burau4.ThreeCover
open Nielsen TurnCollection

private def undo : Move → Move
  | .swapBasis => .swapBasis
  | .invertFirst => .invertFirst
  | .leftMultiplySecond => .leftMultiplySecondInverse
  | .leftMultiplySecondInverse => .leftMultiplySecond

private theorem reversible (m : Move) : (undo m).substitute.comp m.substitute =
    MonoidHom.id (FreeGroup Bool) := by
  apply FreeGroup.ext_hom
  intro i
  cases m <;> cases i <;> simp [undo,Move.image]

theorem reword_ne_one (l : List Move) {w : FreeGroup Bool} (hn : w ≠ 1) :
    reword l w ≠ 1 := by
  induction l generalizing w with
  | nil => exact hn
  | cons m l ih =>
    apply ih (w := m.substitute w)
    intro e
    have hh : (undo m).substitute (m.substitute w) = w :=
      DFunLike.congr_fun (reversible m) w
    rw [e,map_one] at hh
    exact hn hh.symm

def Eligible (w : FreeGroup Bool) : Prop :=
  w ∈ ⁅cover,cover⁆ ∧ w ∈ ⁅EvenFold.even,EvenFold.even⁆ ∧
  28 ≤ w.toWord.length ∧ ∀ b : Bool, 14 ≤ (w.toWord.map Prod.fst).count b

theorem eligible_reword {w : FreeGroup Bool} (hn : w ≠ 1) (hk : rho (foldFree w) = 1)
    (l : List Move) : Eligible (reword l w) := by
  have he := (reword_ker l w).mpr hk
  have hm := reword_ne_one l hn
  exact ⟨mem_commutator_of_rho_eq_one he,EvenFold.mem_commutator_even_of_rho_eq_one he,
    fold_length _ he hm,fold_count _ (by rwa [FreeGroup.mk_toWord]) (by rwa [FreeGroup.mk_toWord])⟩

theorem kernel_braid {x : Braid} (hn : x ≠ 1) (hk : rho x = 1) :
    ∃! w : FreeGroup Bool, foldFree w = x ∧ ∀ l, Eligible (reword l w) := by
  obtain ⟨w,hw,hu⟩ := kernel_word hk
  have h : w ≠ 1 := fun e => hn (hw.symm.trans (by rw [e,map_one]))
  exact ⟨w,⟨hw,eligible_reword h (by rwa [hw])⟩,fun v hv => hu v hv.1⟩

theorem faithful_iff_eligible :
    Faithful ↔ ∀ w : FreeGroup Bool, (∀ l, Eligible (reword l w)) → rho (foldFree w) ≠ 1 := by
  constructor
  · intro hf w h he
    have hne := (h []).2.2.1
    change 28 ≤ w.toWord.length at hne
    have hw : w = 1 :=
      foldFree_injective ((hf (he.trans (map_one rho).symm)).trans (map_one foldFree).symm)
    simp [hw,FreeGroup.toWord_one] at hne
  · intro h
    apply (MonoidHom.ker_eq_bot_iff rho).mp
    apply bot_unique
    intro x hx
    change x = 1
    by_contra hn
    obtain ⟨w,⟨hw,he⟩,_⟩ := kernel_braid hn hx
    exact h w he (by rw [hw]; exact hx)

end Burau4.ThreeCover
