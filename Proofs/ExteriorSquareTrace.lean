module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs

public section

/-! Strict valuations for groups of adjacent nonprincipal trace terms. -/

namespace Burau4.ExteriorSquareTrace

/-- Each error contributes at least one more degree than its outgoing scalar. -/
theorem total_order_at_least (orders : List (ℕ × ℕ))
    (h : ∀ p ∈ orders, p.2 + 1 ≤ p.1) :
    (orders.map Prod.snd).sum + orders.length ≤ (orders.map Prod.fst).sum := by
  induction orders with
  | nil => simp
  | cons p rest ih =>
    have hp := h p (by simp)
    have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- A group of at least two errors also pays for its incoming scalar. -/
theorem adjacent_errors_strict (orders : List (ℕ × ℕ))
    (h : ∀ p ∈ orders, p.2 + 1 ≤ p.1) (hlength : 2 ≤ orders.length)
    (incoming : ℕ) (hin : incoming ≤ 1) :
    incoming + (orders.map Prod.snd).sum < (orders.map Prod.fst).sum := by
  have := total_order_at_least orders h
  omega

/-- If every factor uses an error, there is no additional incoming scalar. -/
theorem all_errors_strict (orders : List (ℕ × ℕ))
    (h : ∀ p ∈ orders, p.2 + 1 ≤ p.1) (hlength : 0 < orders.length) :
    (orders.map Prod.snd).sum < (orders.map Prod.fst).sum := by
  have := total_order_at_least orders h
  omega

end Burau4.ExteriorSquareTrace
