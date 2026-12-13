import Proofs.CompassEightCase

/-! On any arc the matches ending there use at most one more
letter of either kind than the arc contains. This gives bounds
for arbitrary partitions of the cycle, allowing a different
minority direction on each arc. -/
namespace Burau4.Compass
noncomputable section

theorem matching_append (b : Bits) (l r : List Bool) :
    matching b (l++r) = matching b l + matching (carry b l) r := by
  induction l generalizing b <;> simp [matching,carry, *,Nat.add_assoc]

theorem matching_budget (b : Bits) (w : List Bool) (d : Bool) :
    matching b w + (takePair (carry b w) d).toNat ≤
    w.count (!d) + (takePair b d).toNat := by
  induction w generalizing b with
  | nil => simp [matching,carry]
  | cons e w ih =>
    have := ih (pushBit b e)
    rw [matching,show carry b (e::w) = carry (pushBit b e) w from rfl]
    cases d <;> cases e <;> simp [takePair,pushBit,update,next] at * <;>
      first | omega | (cases h : b none <;> simp [h] at * <;> omega)
            | (cases h : b (some false) <;> simp [h] at * <;> omega)

theorem matching_cap (b : Bits) (w : List Bool) : matching b w ≤ minority w + 1 := by
  have hp := matching_budget b w true
  have hq := matching_budget b w false
  simp only [Bool.not_true,Bool.not_false] at hp hq
  have hb (d) : (takePair b d).toNat ≤ 1 := by cases takePair b d <;> decide
  unfold minority
  have := hb true
  have := hb false
  omega

def arcBudget (arcs : List (List Bool)) : ℕ :=
  (arcs.map fun l => minority l + 1).sum

theorem matching_flatten (b : Bits) (arcs : List (List Bool)) :
    matching b arcs.flatten ≤ arcBudget arcs := by
  induction arcs generalizing b with
  | nil => exact le_rfl
  | cons l arcs ih =>
    rw [List.flatten_cons,matching_append]
    exact Nat.add_le_add (matching_cap _ _) (ih _)

theorem Square.partition {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    (arcs : List (List Bool)) (hr : w ~r arcs.flatten) : 8 ≤ arcBudget arcs :=
  ((h.rotate hr).eight_pairs (hr.perm.length_eq ▸ ho)).trans (matching_flatten _ arcs)

theorem Square.cut {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    {l r : List Bool} (hr : w ~r l++r) :
    6 ≤ l.count true + r.count false := by
  have he := h.partition ho [l,r] (by simpa using hr)
  simp [arcBudget,minority] at he
  omega

theorem Square.arc {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    {l r : List Bool} (hr : w ~r l++r) :
    l.count false + 6 ≤ l.count true + w.count false := by
  have := h.cut ho hr
  rw [hr.perm.count_eq false,List.count_append]
  omega

theorem Square.run_cap {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    {n : ℕ} {r : List Bool} (hr : w ~r List.replicate n false ++ r) :
    n + 6 ≤ w.count false := by
  simpa [List.count_replicate] using h.arc ho hr


theorem Square.double_q {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    (hq : w.count false = 8) :
    ∃ r, w ~r true::false::false::true::r := by
  have hm := h.eight_minority ho
  unfold minority at hm
  obtain ⟨n,r,hn,hr⟩ := h.required_q (by omega)
  have he : w ~r List.replicate n false ++ (true::r ++ [true]) :=
    hr.trans (by simpa using
      (List.IsRotated.cons_append_singleton (a := true) (l := List.replicate n false ++ true::r)))
  have := h.run_cap ho he
  rw [show n = 2 by omega] at hr
  exact ⟨r,hr⟩

theorem Square.no_excess {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    (hq : w.count false = 8) {l r : List Bool} (hr : w ~r l++r) :
    l.count false ≤ l.count true + 2 := by
  have := h.arc ho hr
  omega

end
end Burau4.Compass
