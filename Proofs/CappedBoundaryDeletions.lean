import Proofs.CappedBoundaryPushFree

/-! A nontrivial kernel on the three boundary pushes has a nontrivial
word killed by all four peripheral deletions. -/
namespace Burau4.CappedBoundaryPush

open scoped commutatorElement

private abbrev F := FreeGroup (Fin 3)
local notation "x" => (FreeGroup.of (0 : Fin 3))
local notation "y" => (FreeGroup.of (1 : Fin 3))
local notation "z" => (FreeGroup.of (2 : Fin 3))

private def omitColor (i : Fin 3) : F →* F :=
  FreeGroup.lift fun j => if i = j then 1 else FreeGroup.of j

private def omitFourth : F →* F := FreeGroup.lift (![x, y, (x * y)⁻¹] : Fin 3 → F)

/-- Delete one of the four peripheral loops. The fourth is represented by
`(x * y * z)⁻¹`, so deleting it imposes `z = (x * y)⁻¹`. -/
def deletePeripheral : Fin 4 → F →* F := ![omitColor 0, omitColor 1, omitColor 2, omitFourth]

private def peripheralGenerator : Fin 4 → F := ![x, y, z, x * y * z]
private def otherGenerator : Fin 4 → F := ![y, z, x, x]

private theorem delete_generator (i : Fin 4) : deletePeripheral i (peripheralGenerator i) = 1 := by
  fin_cases i <;> simp [deletePeripheral, peripheralGenerator, omitColor, omitFourth]

private theorem deletion_noncommuting (i : Fin 4) :
    ∃ u ∈ (deletePeripheral i).ker, ∃ v ∈ (deletePeripheral i).ker, ¬ Commute u v := by
  refine ⟨peripheralGenerator i, delete_generator i,
    otherGenerator i * peripheralGenerator i * (otherGenerator i)⁻¹, ?_, ?_⟩
  · change deletePeripheral i _ = 1
    simp [delete_generator]
  · fin_cases i <;> simp only [Commute, SemiconjBy] <;> decide

private theorem kernel_inter_delete {K : Subgroup F} [K.Normal] {w : F}
    (hw : w ∈ K) (hne : w ≠ 1) (i : Fin 4) :
    ∃ v ∈ K ⊓ (deletePeripheral i).ker, v ≠ 1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := deletion_noncommuting i
  have witness {p : F} (hp : p ∈ (deletePeripheral i).ker) (h : ¬ Commute w p) :
      ∃ v ∈ K ⊓ (deletePeripheral i).ker, v ≠ 1 := by
    have hc := Subgroup.commutator_mem_commutator hw hp
    exact ⟨⁅w, p⁆, ⟨Subgroup.commutator_le_left _ _ hc, Subgroup.commutator_le_right _ _ hc⟩,
      fun e => h (commutatorElement_eq_one_iff_commute.mp e)⟩
  by_cases h : Commute a w
  · exact witness hb (fun h' => hab (IsFreeGroup.commute_trans h h' hne))
  · exact witness ha (fun h' => h h'.symm)

/-- Each nontrivial integral kernel contains a nontrivial word which is
trivial on all four peripheral deletions. -/
theorem exists_deleted_kernel_of_kernel {w : F} (hne : w ≠ 1)
    (h : rho (pushFree w) = 1) :
    ∃ v : F, v ≠ 1 ∧ rho (pushFree v) = 1 ∧ ∀ i, deletePeripheral i v = 1 := by
  have hker : w ∈ (rho.comp pushFree).ker := h
  obtain ⟨w₀, h₀, hn₀⟩ := kernel_inter_delete hker hne 0
  obtain ⟨w₁, h₁, hn₁⟩ := kernel_inter_delete h₀ hn₀ 1
  obtain ⟨w₂, h₂, hn₂⟩ := kernel_inter_delete h₁ hn₁ 2
  obtain ⟨v, hv, hnv⟩ := kernel_inter_delete h₂ hn₂ 3
  refine ⟨v, hnv, hv.1.1.1.1, ?_⟩
  intro i
  fin_cases i
  · exact hv.1.1.1.2
  · exact hv.1.1.2
  · exact hv.1.2
  · exact hv.2

/-- The faithful target reduces to words killed by the four deletions. -/
theorem faithful_iff_deleted_kernel : Faithful ↔
    ∀ w : F, (∀ i, deletePeripheral i w = 1) → rho (pushFree w) = 1 → w = 1 := by
  rw [faithful_iff_free_push]
  constructor
  · intro h w _ hw
    exact h (hw.trans (map_one (rho.comp pushFree)).symm)
  · intro h
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    rw [Subgroup.mem_bot]
    by_contra hne
    obtain ⟨v, hv, hr, hd⟩ := exists_deleted_kernel_of_kernel hne hw
    exact hv (h v hd hr)

end Burau4.CappedBoundaryPush
