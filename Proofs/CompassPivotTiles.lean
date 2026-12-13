import Proofs.CompassPivotTransport

/-! Partition a path at visits to the two nonpivot colors. Exchange short and long tiles and start from the opposite color. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


inductive Leg where
  | short
  | long
  | back
  deriving DecidableEq, Repr

def advance (a : Bool) : Leg → Bool
  | .short | .long => !a
  | .back => a

def block (a : Bool) : Leg → List Bool
  | .short => [a]
  | .long => [!a,!a]
  | .back => [!a,a]

def other : Leg → Leg
  | .short => .long
  | .long => .short
  | .back => .back

def read : Bool → List Leg → List Bool
  | _,[] => []
  | a,d::l => block a d ++ read (advance a d) l

def stop : Bool → List Leg → Bool
  | a,[] => a
  | a,d::l => stop (advance a d) l

def change (a : Bool) (l : List Leg) := read (!a) (l.map other)

theorem local_eq (a : Bool) (d : Leg) :
    EquivAt a (advance a d) (block a d) (block (!a) (other d)) := by
  cases d
  · simpa [advance,block,other] using EquivAt.direct a
  · exact EquivAt.double a
  · simpa [advance,block,other] using EquivAt.bend a

theorem changed (a : Bool) (l : List Leg) :
    EquivAt a (stop a l) (read a l) (change a l) := by
  induction l generalizing a with
  | nil => exact EquivAt.nil _
  | cons d l ih =>
    have he : advance (!a) (other d) = !advance a d := by cases d <;> rfl
    rw [stop,read,change,List.map_cons,read,he]
    exact (local_eq a d).append (ih _)

theorem change_other (a : Bool) (l : List Leg) : change (!a) (l.map other) = read a l := by
  have he : other ∘ other = id := by funext d; cases d <;> rfl
  simp [change,List.map_map,he]

theorem stop_other (a : Bool) (l : List Leg) : stop (!a) (l.map other) = !stop a l := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons,stop,stop,show advance (!a) (other d) = !advance a d by cases d <;> rfl,ih]

end
end Burau4.Compass.Pivot
