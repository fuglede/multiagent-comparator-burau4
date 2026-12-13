import Proofs.CompassGapCuts
import Proofs.CompassFlip

/-! The length of any zero corner is bounded in terms of just
the multiplicity of the less frequent letter. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

private theorem by_length {motive : List Bool → Prop} (l : List Bool)
    (ind : ∀ l, (∀ s : List Bool, s.length < l.length → motive s) → motive l) : motive l := by
  generalize e : l.length = k
  induction k using Nat.strong_induction_on generalizing l with
  | ind k ih => exact ind l fun s hs => ih s.length (by omega) s rfl

theorem low_cap (l : List Bool) (a b : Bool) : low a b l ≤ cap (cost a b l) := by
  induction l using by_length generalizing a b with
  | ind l ih =>
    by_cases ht : Trimmed a b l
    · obtain hz|hm := Nat.eq_zero_or_pos (cost a b l)
      · have he := empty_of_cost_zero ht hz
        subst l
        cases a <;> cases b <;> simp [cost] at hz
        have hh : bridge false false [] = disc := by
          simp [bridge,edge,pencil,proj_square,show projector 0 0 = 1 from rfl]
        have hn : disc.coeff 0 ≠ 0 := by simp [disc,coeff_zero_eq_eval_zero]
        rw [low,hh]
        exact (natTrailingDegree_le_of_ne_zero hn).trans (Nat.zero_le _)
      · by_contra! h
        have hh := size_of_gaps hm (gaps_capped ht ih (.inl h))
        exact h.not_ge ((low_size _ _ _).trans hh)
    · unfold Trimmed at ht
      rw [not_and_or] at ht
      push Not at ht
      rcases ht with ⟨rfl,u,rfl⟩|⟨rfl,u,rfl⟩
      · have he := ih u (by simp) false b
        simpa [low,cost,bridge_left] using he
      · have he := ih u (by simp) a false
        simpa [low,cost,bridge_right] using he

theorem length_cap {l : List Bool} (h : pencil l 0 0 = 0) :
    l.length + 2 ≤ cap (l.count false + 2) := by
  have ht : Trimmed true true l := by simp [Trimmed]
  have hm : cost true true l = l.count false + 2 := by simp [cost]; omega
  rw [← hm]
  exact size_of_gaps (by omega) (gaps_capped ht (fun r _ => low_cap r) (.inr (by simpa using h)))

theorem minority_cap {l : List Bool} (h : pencil l 0 0 = 0) :
    l.length + 2 ≤ cap (min (l.count false) (l.count true) + 2) := by
  rcases min_choice (l.count false) (l.count true) with he|he <;> rw [he]
  · exact length_cap h
  · have hh : (flip l).count false = l.count true :=
      List.count_map_of_injective l (!·) (by decide) true
    have hg := length_cap ((flip_corner l).mpr h)
    rwa [hh,show (flip l).length = l.length from List.length_map _] at hg

end
end Burau4.Compass
