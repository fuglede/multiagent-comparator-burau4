import Proofs.CompassPivotParse

/-! Cost of the move in each direction and its boundary correction. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


def gain (a d : Bool) : List Leg → ℕ
  | [] => 0
  | c::l => (if c = .short ∧ a = d then 1 else 0) + gain (advance a c) d l

def loss (a d : Bool) : List Leg → ℕ
  | [] => 0
  | c::l => (if c = .long ∧ (!a) = d then 1 else 0) + loss (advance a c) d l

theorem change_cons (a : Bool) (c : Leg) (l : List Leg) :
    change a (c::l) = block (!a) (other c) ++ change (advance a c) l := by
  cases c <;> rfl

theorem count_change (a d : Bool) (l : List Leg) :
    (change a l).count d + loss a d l = (read a l).count d + gain a d l := by
  induction l generalizing a with
  | nil => simp [read,change,gain,loss]
  | cons c l ih =>
    have he := ih (advance a c)
    rw [read,change_cons,List.count_append,List.count_append,loss,gain]
    cases c <;> cases a <;> cases d <;> simp [block,other,advance] at he ⊢ <;> omega

theorem has (a d : Bool) (l : List Leg) :
    d ∈ change a l ↔ d ∈ read a l := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    rw [change_cons,read,List.mem_append,List.mem_append,ih]
    cases c <;> simp [block,other,or_comm]

theorem drift (a : Bool) (l : List Leg) :
    (change a l).count true + (read a l).count false + (stop a l).toNat =
    (read a l).count true + (change a l).count false + a.toNat := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    have he := ih (advance a c)
    cases c <;> cases a <;> simp [change_cons,read,stop,advance,block,other] at he ⊢ <;> omega

theorem length_change (a : Bool) (l : List Leg) :
    (change a l).length + l.count .long = (read a l).length + l.count .short := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    have he := ih (advance a c)
    cases c <;> simp [change_cons,read,advance,block,other] at he ⊢ <;> omega

def move (a : Bool) (w : List Bool) := change a (legs a w)

theorem move_at (a : Bool) (w : List Bool) :
    EquivAt a (stop a (legs a w)) (w ++ endPad a w) (move a w) := by
  simpa only [move,read_parse] using changed a (legs a w)

end
end Burau4.Compass.Pivot
