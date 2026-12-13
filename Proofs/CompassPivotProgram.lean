import Proofs.CompassPivotShare

/-! Compose arbitrary changes of pivot and cut the two P tails. Every intermediate path has the same normalized link. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


def trimLeft : List Bool → List Bool
  | [] => []
  | false::r => false::r
  | true::r => trimLeft r

def trim (w : List Bool) := (trimLeft (trimLeft w).reverse).reverse

theorem share_left (w : List Bool) : Share w (trimLeft w) := by
  induction w with
  | nil => exact Share.refl _
  | cons d w ih =>
    cases d
    · exact Share.refl _
    · exact (prepend w).symm.trans ih

theorem share_trim (w : List Bool) : Share w (trim w) :=
  (share_left _).trans ((mirror _).trans ((share_left _).trans (mirror _)))

theorem left_q (w : List Bool) : (trimLeft w).count false = w.count false := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> simp [trimLeft,ih]

theorem trim_q (w : List Bool) : (trim w).count false = w.count false := by
  simp [trim,left_q]

def switch : Option Bool → List Bool → List Bool
  | some a,w => move a w
  | none,w => move false (true::w)

theorem switch_share (i : Option Bool) (w : List Bool) : Share w (switch i w) := by
  cases i
  · exact (prepend _).trans (share_move _ _)
  · exact share_move _ _

inductive Op where
  | pivot (i : Option Bool)
  | mirror
  | trim
  deriving DecidableEq, Repr

def act : Op → List Bool → List Bool
  | .pivot i,w => switch i w
  | .mirror,w => w.reverse
  | .trim,w => trim w

def play : List Op → List Bool → List Bool
  | [],w => w
  | i::l,w => play l (act i w)

theorem play_share (l : List Op) (w : List Bool) : Share w (play l w) := by
  induction l generalizing w with
  | nil => exact Share.refl _
  | cons i l ih =>
    apply Share.trans (v := act i w) _ (ih _)
    cases i
    · exact switch_share _ _
    · exact mirror _
    · exact share_trim _

theorem move_delta (a : Bool) (w : List Bool) :
    (move a w).count false + loss a false (legs a w) = w.count false + gain a false (legs a w) := by
  have he := count_change a false (legs a w)
  rw [read_parse] at he
  simpa [move,endPad,apply_ite] using he

end
end Burau4.Compass.Pivot
