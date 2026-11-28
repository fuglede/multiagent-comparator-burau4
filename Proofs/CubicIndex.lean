import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Burau4.CubicJet

abbrev BlindCoordinates := Multiplicative (Fin 4 → ℤ)
private abbrev Residues := Multiplicative (ZMod 6 × ZMod 6 × ZMod 2)

private def residues : BlindCoordinates →* Residues where
  toFun k := Multiplicative.ofAdd ((k.toAdd 0 : ZMod 6), (k.toAdd 3 : ZMod 6),
    ((k.toAdd 1 - k.toAdd 2 : ℤ) : ZMod 2))
  map_one' := by decide
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext
    · exact Int.cast_add _ _
    · exact Int.cast_add _ _
    · change ((p.toAdd 1 + q.toAdd 1 - (p.toAdd 2 + q.toAdd 2) : ℤ) : ZMod 2) =
        ((p.toAdd 1 - p.toAdd 2 : ℤ) : ZMod 2) + ((q.toAdd 1 - q.toAdd 2 : ℤ) : ZMod 2)
      push_cast
      abel

/-- The divisibility conditions on the four quadratic-blind coordinates. -/
def congruenceLattice : Subgroup BlindCoordinates := residues.ker

theorem mem_congruenceLattice (k : Fin 4 → ℤ) :
    Multiplicative.ofAdd k ∈ congruenceLattice ↔ 6 ∣ k 0 ∧ 6 ∣ k 3 ∧ 2 ∣ (k 1 - k 2) := by
  change ((k 0 : ZMod 6), (k 3 : ZMod 6), ((k 1 - k 2 : ℤ) : ZMod 2)) = (0,0,0) ↔ _
  norm_num only [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem residues_surjective : Function.Surjective residues := by
  intro r
  let k : Fin 4 → ℤ := ![ZMod.cast r.toAdd.1, ZMod.cast r.toAdd.2.2, 0, ZMod.cast r.toAdd.2.1]
  use Multiplicative.ofAdd k
  apply Multiplicative.toAdd.injective
  ext
  · exact ZMod.intCast_zmod_cast r.toAdd.1
  · exact ZMod.intCast_zmod_cast r.toAdd.2.1
  · change (((ZMod.cast r.toAdd.2.2 : ℤ) - 0 : ℤ) : ZMod 2) = r.toAdd.2.2
    rw [sub_zero]
    exact ZMod.intCast_zmod_cast _

/-- The cubic congruence lattice has index 72 in the four blind coordinates. -/
theorem congruenceLattice_index : congruenceLattice.index = 72 := by
  rw [Subgroup.index_eq_card]
  change Nat.card (BlindCoordinates ⧸ residues.ker) = 72
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective residues residues_surjective).toEquiv]
  change Nat.card (ZMod 6 × ZMod 6 × ZMod 2) = 72
  simp [Nat.card_eq_fintype_card, ZMod.card]

end Burau4.CubicJet
