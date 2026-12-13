import Proofs.CompassOpenArcs

/-! The two halves of the retracing have equal numbers of internal
direction changes. The reversal and triangle contribute two more. -/
namespace Burau4.Compass
noncomputable section

def internalChanges : List Bool → ℕ
  | [] => 0
  | d::w => follows d w

private theorem back_cons (d : Bool) (w : List Bool) :
    back (d::w) = back w ++ [!d] := by simp [back]

private theorem last_round (d : Bool) (w : List Bool) :
    ((d::w) ++ back (d::w)).getLast? = some (!d) := by
  rw [back_cons,← List.append_assoc]
  rw [List.getLast?_append]; rfl

theorem round_changes (d : Bool) (w : List Bool) :
    follows d ((d::w) ++ back (d::w)) = 2*follows d w + 1 := by
  induction w generalizing d with
  | nil => cases d <;> rfl
  | cons e w ih =>
    rw [back_cons d,List.cons_append,follows,← List.append_assoc,
      follows_append,last_round]
    have he := ih e
    rw [List.cons_append,follows] at he ⊢
    cases d <;> cases e <;> simp [follows] at * <;> omega

theorem loop_changes (d : Bool) (w : List Bool) :
    changes (loop (d::w)) = 2*follows d w + 2 := by
  have he := round_changes d w
  simp only [changes,loop,List.getLast?_append,List.getLast?_cons,List.getLast?_nil,
    Option.getD_none,Option.getD_some,Option.some_or]
  rw [follows_append,last_round]
  rw [List.cons_append,follows] at he ⊢
  cases d <;> simp [follows] at * <;> omega

theorem corner_four_changes {w : List Bool} (h : pencil w 0 0 = 0) :
    4 ≤ internalChanges w := by
  have he := ((loop_square_iff _).mpr h).ten_changes (by rw [loop_length]; omega)
  cases w with
  | nil => have := corner_length h; simp at this
  | cons d w =>
    rw [loop_changes] at he
    rw [internalChanges]
    omega

end
end Burau4.Compass
