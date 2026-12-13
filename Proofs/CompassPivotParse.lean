import Proofs.CompassPivotTiles

/-! A deterministic parser. One trailing P suffices when the path ends on the pivot. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

def endPad (a : Bool) (w : List Bool) :=
  if finish (some a) w = none then [true] else []

def legs : Bool → List Bool → List Leg
  | _,[] => []
  | a,d::r =>
    if d = a then .short :: legs (!a) r
    else match r with
    | [] => [if a then .back else .long]
    | e::t =>
      if e = a then .back :: legs a t else .long :: legs (!a) t

theorem finish_short (a : Bool) (w : List Bool) :
    finish (some a) (a::w) = finish (some (!a)) w := by cases a <;> rfl

theorem finish_long (a : Bool) (w : List Bool) :
    finish (some a) ((!a)::(!a)::w) = finish (some (!a)) w := by cases a <;> rfl

theorem finish_back (a : Bool) (w : List Bool) :
    finish (some a) ((!a)::a::w) = finish (some a) w := by cases a <;> rfl

theorem ending (a : Bool) (l : List Leg) :
    finish (some a) (read a l) = some (stop a l) := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih =>
    cases d <;> simp only [read,block,stop,List.cons_append,List.nil_append,advance,
      finish_short,finish_long,finish_back,ih]

theorem parse_read (a : Bool) (l : List Leg) : legs a (read a l) = l := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih =>
    cases d <;> simp only [read,block,advance,List.cons_append,List.nil_append] <;> rw [legs.eq_def] <;> simp [ih]

theorem read_parse (a : Bool) (w : List Bool) :
    read a (legs a w) = w ++ endPad a w := by
  fun_induction legs
  · rfl
  · simp only [read,block,advance,List.cons_append,List.nil_append,endPad,finish_short]
    congr 1
  · rename_i a d hd
    cases a <;> cases d <;> first | contradiction | rfl
  · rename_i d a t hd ih
    have h : d = !a := by revert hd; cases a <;> cases d <;> decide
    subst d
    simp [read,block,advance,ih,endPad,finish_back]
  · rename_i a d hd e t he ih
    have h : d = !a := by revert hd; cases a <;> cases d <;> decide
    have g : e = !a := by revert he; cases a <;> cases e <;> decide
    subst d e
    simp [read,block,advance,ih,endPad,finish_long]

end
end Burau4.Compass.Pivot
