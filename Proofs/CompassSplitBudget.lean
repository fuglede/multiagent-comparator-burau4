import Proofs.CompassSplitOptions

/-! The context of two deleted multiples of six determines their total
and at most two candidate splits. When the trace is constant, move the
entire amount to the earlier position. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def budget (l r : List Bool) : ℕ :=
  ((scanMoment (l++r)).2.2.2 - high (l++r) - 1).toNat / 4

def options (l r : List Bool) : Finset ℕ :=
  choices (mixed l r) (mixed r l) (targetTrace l r (budget l r)) (budget l r)

theorem options_size (l r : List Bool) : (options l r).card ≤ 2 :=
  choices_size _ _ _ _

variable {l r : List Bool} {i j : ℕ}

theorem Square.budget_eq (h : Square (splitWord l r i j)) : budget l r = i+j := by
  have he := h.split_total
  rw [budget,scanMoment_spec]
  dsimp only
  omega

theorem Square.split_target (h : Square (splitWord l r i j))
    (ho : (splitWord l r i j).length % 2 = 1) :
    scale6 i * mixed l r + scale6 j * mixed r l = targetTrace l r (i+j) :=
  (split_trace_eq l r i j).mp ((trace_iff h.closed ho).mpr h.eq)

theorem Square.split_options (h : Square (splitWord l r i j))
    (ho : (splitWord l r i j).length % 2 = 1) :
    i ∈ options l r ∨ (0 < j ∧ (i+j) ∈ options l r ∧ Square (splitWord l r (i+j) 0)) := by
  have he := h.split_target ho
  rw [options,h.budget_eq]
  by_cases hn : mixed l r ≠ 0 ∨ mixed r l ≠ 0
  · exact .inl (mem_choices he hn)
  push Not at hn
  have ht : targetTrace l r (i+j) = 0 := by simpa [hn.1,hn.2] using he.symm
  have hm : (i+j) ∈ choices (mixed l r) (mixed r l) (targetTrace l r (i+j)) (i+j) := by
    simp [choices,hn.1,hn.2]
  rcases Nat.eq_zero_or_pos j with hj|hj
  · exact .inl (by simpa [hj] using hm)
  exact .inr ⟨hj,hm,split_flat ⟨hn.1,hn.2,ht⟩ ((split_closed _ _ _ _).mp h.closed)
    ((split_odd _ _ _ _).mp ho) _ _ rfl⟩

theorem split_exists (l r : List Bool) (ho : (l++r).length % 2 = 1) :
    (∃ i j, Square (splitWord l r i j)) ↔
      ∃ i ∈ options l r, i ≤ budget l r ∧ Square (splitWord l r i (budget l r - i)) := by
  constructor
  · rintro ⟨i,j,h⟩
    rw [h.budget_eq]
    rcases h.split_options ((split_odd _ _ _ _).mpr ho) with hi|⟨_,hk,hg⟩
    · exact ⟨i,hi,by omega,by simpa using h⟩
    · exact ⟨i+j,hk,le_rfl,by simpa using hg⟩
  · rintro ⟨i,_,_,h⟩
    exact ⟨_,_,h⟩

end
end Burau4.Compass
