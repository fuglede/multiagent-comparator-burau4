import Proofs.CompassMatching

/-! A matched pair uses one direction change. Two successive
changes cannot both be used. -/
namespace Burau4.Compass
noncomputable section

def follows : Bool → List Bool → ℕ
  | _, [] => 0
  | d, e::r => (d != e).toNat + follows e r

def changes (w : List Bool) := follows (w.getLast?.getD false) w

theorem follows_append (d : Bool) (l r : List Bool) :
    follows d (l++r) = follows d l + follows (l.getLast?.getD d) r := by
  induction l generalizing d <;> simp [follows,List.getLast?_cons, *,Nat.add_assoc]

theorem changes_rotate {w r : List Bool} (hr : w ~r r) : changes w = changes r := by
  obtain ⟨n,rfl⟩ := hr
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp
    | cons d w =>
      rw [List.rotate_cons_succ,← ih]
      simp [changes,follows_append,List.getLast?_cons,follows,Nat.add_comm]

theorem follows_parity (d : Bool) (w : List Bool) :
    (d.toNat + follows d w) % 2 = (w.getLast?.getD d).toNat := by
  induction w generalizing d with
  | nil => cases d <;> rfl
  | cons e w ih =>
    have := ih e
    rw [follows,List.getLast?_cons,Option.getD_some]
    cases d <;> cases e <;> simp at * <;> omega

theorem changes_even (w : List Bool) : changes w % 2 = 0 := by
  unfold changes
  have he := follows_parity (w.getLast?.getD false) w
  cases h : w.getLast? <;> simp only [h,Option.getD_none,Option.getD_some] at he ⊢ <;> omega

theorem pushed (b : Bits) (d : Bool) : takePair (pushBit b d) d = false := by
  cases d <;> rfl

theorem cyclic_ready {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    takePair (cyclicBits w) (w.getLast?.getD false) = false := by
  rw [← h.fixedBits ho]
  induction w using List.reverseRecOn with
  | nil => simp at ho
  | append_singleton w d => simpa [carry] using pushed (carry (cyclicBits (w++[d])) w) d

theorem pair_le (b : Bits) (d e : Bool) (hb : takePair b d = false) :
    (takePair b e).toNat ≤ (d != e).toNat := by
  by_cases h : d = e
  · subst e; simp [hb]
  · rw [show (d != e).toNat = 1 by cases d <;> cases e <;> first | rfl | contradiction]; cases takePair b e <;> decide

theorem matching_le (b : Bits) (d : Bool) (w : List Bool) (hb : takePair b d = false) :
    matching b w ≤ follows d w := by
  induction w generalizing b d with
  | nil => exact le_rfl
  | cons e w ih =>
    exact Nat.add_le_add (pair_le b d e hb) (ih _ _ (pushed b e))

theorem conflict (b : Bits) (d : Bool) (w : List Bool) (hb : takePair b d = false) :
    matching b (false::true::false::w) < follows d (false::true::false::w) := by
  have h₁ := pair_le b d false hb
  have h₂ := matching_le _ _ w (pushed (pushBit (pushBit b false) true) false)
  have he : (takePair (pushBit b false) true).toNat +
      (takePair (pushBit (pushBit b false) true) false).toNat = 1 := by
    change (!b none).toNat + (!!b none).toNat = 1
    cases b none <;> rfl
  simp only [matching,follows,show (true != false).toNat = 1 by rfl,
    show (false != true).toNat = 1 by rfl]
  omega

end
end Burau4.Compass
