import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Chain

namespace Burau4

/-- The sign and the Laurent exponent of one crossing term. -/
private def termAtNegOne (crossing : ℤ × ℤ) : ℤ :=
  crossing.1 * if crossing.2 % 2 = 0 then 1 else -1

/-- Consecutive signs agree when the exponent difference is even and are
opposite when it is odd. -/
private def parityCompatible (first second : ℤ × ℤ) : Prop :=
  first.1 = if (second.2 - first.2) % 2 = 0 then second.1 else -second.1

private theorem termAtNegOne_eq_of_parityCompatible {first second : ℤ × ℤ}
    (h : parityCompatible first second) : termAtNegOne first = termAtNegOne second := by
  unfold parityCompatible at h
  by_cases firstEven : first.2 % 2 = 0 <;> by_cases secondEven : second.2 % 2 = 0
  · have diffEven : (second.2 - first.2) % 2 = 0 := by omega
    simpa [termAtNegOne, firstEven, secondEven, diffEven] using h
  · have diffOdd : (second.2 - first.2) % 2 ≠ 0 := by omega
    simpa [termAtNegOne, firstEven, secondEven, diffOdd] using h
  · have diffOdd : (second.2 - first.2) % 2 ≠ 0 := by omega
    simp [termAtNegOne, firstEven, secondEven, h, diffOdd]
  · have diffEven : (second.2 - first.2) % 2 = 0 := by omega
    simp [termAtNegOne, firstEven, secondEven, h, diffEven]

private theorem natAbs_sum_unit_chain (terms : List ℤ)
    (chain : terms.IsChain (· = ·)) (unit : ∀ t ∈ terms, t = 1 ∨ t = -1) :
    terms.sum.natAbs = terms.length := by
  cases terms with
  | nil => simp
  | cons first rest =>
    have same : first :: rest = List.replicate (first :: rest).length first :=
      (List.isChain_eq_iff_eq_replicate.mp chain) first (by simp)
    rw [congrArg List.sum same, List.sum_replicate]
    change (((first :: rest).length : ℤ) * first).natAbs = (first :: rest).length
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    rcases unit first (by simp) with h | h <;> simp [h]

/-- Under the disk parity relation, the magnitude of the sum of all terms at
`-1` is the number of crossing terms. The geometric interpretation of the
crossing list is supplied separately. -/
theorem moody_parity_count (crossings : List (ℤ × ℤ))
    (parity : crossings.IsChain (fun first second =>
      first.1 = if (second.2 - first.2) % 2 = 0 then second.1 else -second.1))
    (signs : ∀ crossing ∈ crossings, crossing.1 = 1 ∨ crossing.1 = -1) :
    (crossings.map (fun crossing : ℤ × ℤ =>
      crossing.1 * if crossing.2 % 2 = 0 then 1 else -1)).sum.natAbs = crossings.length := by
  change (crossings.map termAtNegOne).sum.natAbs = crossings.length
  rw [← List.length_map (as := crossings) termAtNegOne]
  apply natAbs_sum_unit_chain
  · exact List.isChain_map_of_isChain termAtNegOne
      (fun _ _ h => termAtNegOne_eq_of_parityCompatible h) parity
  · intro value hvalue
    obtain ⟨crossing, hcrossing, rfl⟩ := List.mem_map.mp hvalue
    rcases signs crossing hcrossing with h | h <;> simp only [termAtNegOne, h] <;>
      split <;> simp

end Burau4
