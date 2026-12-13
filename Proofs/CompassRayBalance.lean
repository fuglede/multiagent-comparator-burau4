import Proofs.CompassRayDescent

/-! The free reduction test implies signed balance separately
on every axis. Even a single entry vanishing along a ray forces
the total growth in the two directions to agree. -/
namespace Burau4.Compass.Ray
noncomputable section

def tally (f : Axis → ℤ) (x : Atom) := f x.a * ((x.n : ℤ)-x.m)
def total (f : Axis → ℤ) (l : List Atom) := (l.map (tally f)).sum

theorem total_keep (f : Axis → ℤ) (x : Atom) (l : List Atom) :
    total f (keep x l) = tally f x + total f l := by
  unfold keep
  split
  · rename_i h; simp [tally,h]
  · rfl

theorem total_push (f : Axis → ℤ) (x : Atom) (l : List Atom) :
    total f (push x l) = tally f x + total f l := by
  cases l with
  | nil => exact total_keep _ _ _
  | cons y l =>
    rw [push]
    split
    · rename_i h
      rw [total_keep,show total f (y::l) = tally f y + total f l from rfl]
      simp only [tally,merge,h,Nat.cast_add]
      ring
    · exact total_keep _ _ _

theorem total_cancel (f : Axis → ℤ) (l : List Atom) :
    total f (cancel l) = total f l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show cancel (x::l) = push x (cancel l) from rfl,total_push,ih]
    rfl

theorem flat.balance {l : List Cmd} (h : flat l) (f : Axis → ℤ) : total f (axes l) = 0 := by
  rw [← total_cancel,h]
  rfl

def rate (d : Bool) : List Cmd → ℕ
  | [] => 0
  | .fixed _ :: l => rate d l
  | .grow e m :: l => (if d = e then m else 0) + rate d l

theorem total_axis (l : List Cmd) :
    total (fun _ => 1) (axes l) = (rate false l : ℤ) - rate true l := by
  induction l with
  | nil => simp [total,axes,rate]
  | cons c l ih =>
    cases c with
    | fixed d =>
      rw [rate,rate,← ih,axes,total,List.map_map]
      rfl
    | grow d m =>
      have he (x : Atom) (f : Axis → ℤ) :
          total f (x :: axes l) = tally f x + total f (axes l) := rfl
      cases d <;> simp [axes,he,tally,ih,rate] <;> ring

theorem flat.rates {l : List Cmd} (h : flat l) : rate false l = rate true l := by
  have he := h.balance (fun _ => 1)
  rw [total_axis] at he
  omega

theorem unbalanced {l : List Cmd} (h : rate false l ≠ rate true l) {k : ℕ}
    (hk : width l < 6*k) : Full (pencil (word k l)) :=
  fun _ _ he => h (entry_flat hk he).rates

end
end Burau4.Compass.Ray
