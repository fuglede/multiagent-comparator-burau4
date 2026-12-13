import Proofs.CompassIdleGap

/-! Amortize the derivative cost on the four sign states.
Only P steps at A are free. Consecutive free runs use disjoint
pairs of Q steps and each costs at most a+1 letters. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

def idle : List Bool → ℕ
  | [] => 0
  | false :: r => idle r
  | true :: r => idle r + if state r = .A then 1 else 0

def State.credit : State → ℤ
  | .A => 4
  | .B => 0
  | .C => -2
  | .D => 2

def leading : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: w => leading w + 1

theorem leading_spec {w : List Bool} (hs : state w = .A) :
    ∃ r, w = List.replicate (leading w) true ++ r ∧ state r = .A := by
  induction w with
  | nil => exact ⟨[],rfl,hs⟩
  | cons d w ih =>
    cases d
    · exact ⟨_,rfl,hs⟩
    · have he : state w = .A := by cases h : state w <;> simp [state,h,State.move] at hs ⊢
      obtain ⟨r,hr,ht⟩ := ih he
      refine ⟨r,?_,ht⟩
      rw [leading,List.replicate_succ,List.cons_append,← hr]

def BoundedIdle (w : List Bool) (k : ℕ) :=
  ∀ l n r, w = run l true n r → state r = .A → n ≤ k

/-- Q steps taken from state s, counting from right to left. -/
def fromQ (s : State) : List Bool → ℕ
  | [] => 0
  | true::r => fromQ s r
  | false::r => fromQ s r + if state r = s then 1 else 0

theorem q_balance (w : List Bool) :
    w.count false = 2*fromQ .D w + fromQ .B w + fromQ .C w +
      (if state w = .A then 0 else 1) := by
  induction w with
  | nil => simp [fromQ,state]
  | cons d w ih =>
    cases d <;> cases hs : state w <;>
      simp [hs,fromQ,state,State.move] at ih ⊢ <;> omega

theorem active_exact (w : List Bool) :
    8*(w.count true : ℤ)+4+6*fromQ .B w+10*fromQ .C w =
      8*idle w + 3*toll w + w.count false + (state w).credit := by
  induction w with
  | nil => norm_num [idle,toll,state,State.credit,fromQ]
  | cons d w ih =>
    cases d <;> cases hs : state w <;>
      simp [hs,idle,toll,state,State.credit,State.move,State.cost,fromQ] at ih ⊢ <;> omega

theorem idle_bound (w : List Bool) (k : ℕ) (hb : BoundedIdle (w++[false]) k) :
    let t := w++[false]
    idle t + (if state t = .A then k else 0) ≤
      fromQ .D t * k + (if state t = .A then leading t else 0) := by
  induction w with
  | nil => simp [idle,state,State.move,fromQ]
  | cons d w ih =>
    let t := w ++ [false]
    change BoundedIdle (d::t) k at hb
    have hh := ih (fun l n r e => hb (d::l) n r (congrArg (d :: ·) e))
    change idle t + (if state t = .A then k else 0) ≤
      fromQ .D t * k + (if state t = .A then leading t else 0) at hh
    have ht : state t = .A → leading t ≤ k := by
      intro hs
      obtain ⟨r,hr,he⟩ := leading_spec hs
      exact hb [d] _ r (congrArg (d :: ·) hr) he
    change idle (d::t) + (if state (d::t) = .A then k else 0) ≤
      fromQ .D (d::t) * k + (if state (d::t) = .A then leading (d::t) else 0)
    cases d <;> cases hs : state t <;>
      simp [hs,idle,state,State.move,leading,Nat.add_mul,fromQ] at hh ht ⊢ <;> omega

end
end Burau4.Compass.OpenSlot
