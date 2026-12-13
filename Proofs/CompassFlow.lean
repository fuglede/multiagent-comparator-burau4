import Proofs.CompassGap

/-! The margin is an upper bound on the difference between
the order seen on the eigenline and the order of the whole row. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def margin (a : Bool) (l : List Bool) (m : ℕ) : Prop :=
  ∃ d, Row a l d ∧ low a false l ≤ d + m

theorem initial (a : Bool) (l : List Bool) : margin a l (low a false l) :=
  ⟨0,row_zero _ _,by simp⟩

theorem empty_low (a : Bool) : low a false [] = 0 := by
  have he : (bridge a false []).coeff 0 = 1 := by
    cases a <;> simp [bridge,edge,pencil,proj_square,show projector 0 0 = 1 from rfl,
      disc,coeff_zero_eq_eval_zero]
  exact Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero (show
    (bridge a false []).coeff 0 ≠ 0 by rw [he]; decide))

theorem empty_margin (a : Bool) (m : ℕ) : margin a [] m :=
  ⟨0,row_zero _ _,by rw [empty_low]; omega⟩

theorem margin.close {a b : Bool} {l r : List Bool} {m n : ℕ}
    (h : margin a l m) (hn : m + low false b r < n) :
    bridge a b (join l n r) ≠ 0 ∧ low a b (join l n r) = low a false l + low false b r := by
  obtain ⟨d,hd,hk⟩ := h
  exact hd.gap_long (by omega)

theorem margin.step {a : Bool} {l r : List Bool} {m n : ℕ}
    (h : margin a l m) (hn : m + low false false r < n) (hr : r ≠ []) :
    margin a (join l n r) (low false false r) := by
  have he := (h.close hn).2
  obtain ⟨d,hd,hk⟩ := h
  exact ⟨_,hd.propagate hr (by omega),he.le⟩

/-- Compose any pieces satisfying local separation. A step reads
a P run and an arbitrary nonempty word. -/
inductive Flow : ℕ → ℕ → List Bool → Prop
  | empty (m : ℕ) : Flow m m []
  | piece {m n : ℕ} {r : List Bool} (hr : r ≠ []) (hn : m + low false false r < n) :
      Flow m (low false false r) (List.replicate n true ++ r)
  | append {i j k : ℕ} {v w : List Bool} :
      Flow i j v → Flow j k w → Flow i k (v++w)

theorem Flow.pass {i j : ℕ} {w : List Bool} (f : Flow i j w)
    (a : Bool) (l : List Bool) (h : margin a l i) :
    margin a (l++w) j ∧
      2 * low a false (l++w) + i ≤ 2 * low a false l + w.count true + j := by
  induction f generalizing l with
  | empty => simp [h]
  | @piece i n r hr hn =>
    rw [← List.append_assoc]
    refine ⟨h.step hn hr,?_⟩
    have he := (h.close hn).2
    unfold join at he
    rw [he,List.count_append]
    simp
    omega
  | @append i j k v w _ _ ih ig =>
    obtain ⟨hv,he⟩ := ih l h
    obtain ⟨hw,hf⟩ := ig _ hv
    rw [← List.append_assoc,List.count_append]
    exact ⟨hw,by omega⟩

end
end Burau4.Compass
