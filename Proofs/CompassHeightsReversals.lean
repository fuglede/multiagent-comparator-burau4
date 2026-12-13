import Proofs.CompassHeightsPacking

/-! A reversal between crossings must make at least one excursion on the far side. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

variable {n : ℕ} {k : ℤ} {w : List Bool}

theorem Tight.pivot {a : Bool} {l : List Leg} (h : Tight n k (read a l))
    (hk : k % 3 = if a then 1 else 2) : Tight n (k-a.toNat) (change a l) := by
  refine ⟨h.toIdentityCycle.pivot,stay a l hk h.band,h.least,?_⟩
  intro i u hu hb
  have := h.min i u hu hb
  have := saved a l hk
  omega

def pause (d : Bool) : ℕ → List Bool
  | 0 => []
  | m+1 => d :: (!d) :: pause d m

theorem pause_succ (m : ℕ) (d : Bool) :
    pause d (m+1) = d :: (pause (!d) m ++ [!d]) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pause,ih,pause,Bool.not_not]; rfl

theorem bridge (m : ℕ) (w : List Bool) :
    Pivot.move false ([true,true] ++ pause false m ++ [false,false] ++ w) =
      [true] ++ pause true m ++ [false] ++ Pivot.move false w := by
  have hr : ∀ t, change true (Pivot.legs true (pause false m ++ t)) =
      pause true m ++ change true (Pivot.legs true t) := by
    intro t
    induction m with
    | zero => rfl
    | succ m ih =>
      change (true::false::change true (Pivot.legs true (pause false m ++ t))) = _
      rw [ih]
      rfl
  simp only [Pivot.move,List.append_assoc,List.cons_append,List.nil_append]
  change (true :: change true (Pivot.legs true (pause false m ++ false::false::w))) = _
  rw [hr]
  rfl

theorem Tight.no_shallow_peak (m : ℕ) (hk : k%3 = 2)
    (h : Tight n k ([true,true] ++ pause false m ++ [false,false] ++ w)) : False := by
  induction m generalizing w with
  | _ =>
    have he := (cycle_parse h.closed false).1
    have hu := h
    rw [← he] at hu
    have hh := hu.pivot (by exact hk)
    rw [Bool.toNat_false,Nat.cast_zero,sub_zero,← Pivot.move,bridge] at hh
    first
    | exact hh.bounce hk
    | rename_i m ih
      rw [pause_succ] at hh
      simp only [List.append_assoc,List.cons_append,List.nil_append] at hh
      apply ih (w := Pivot.move false w)
      simpa only [Bool.not_true,List.append_assoc,List.cons_append,List.nil_append] using hh


theorem Tight.no_peak (m : ℕ) (hk : k % 3 = 1)
    (h : Tight n k ([true,true,true] ++ pause false m ++ [false,false,false] ++ w)) :
    False := by
  let v := [true,true] ++ pause false m ++ [false,false,false] ++ w
  have hh : Tight n k ([true] ++ v) := h
  apply Tight.no_shallow_peak (n := n) (k := k+rise [true]) (w := false::(w++[true]))
    m (by simp; omega)
  simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using hh.turn

theorem flip_pause (d : Bool) (m : ℕ) : flip (pause d m) = pause (!d) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pause,flip] at ih ⊢; exact ih

theorem Tight.no_reversal (m : ℕ) (d : Bool) (hk : k % 3 = 1)
    (h : Tight n k ([d,d,d] ++ pause (!d) m ++ [!d,!d,!d] ++ w)) :
    False := by
  cases d
  · have hh := h.flipDir
    have := h.residue
    apply Tight.no_peak (k := n-k) (n := n) (w := flip w) m (by omega)
    simp only [flip,List.map_append,List.map_cons,List.map_nil,Bool.not_false,Bool.not_true] at hh
    rw [show (pause true m).map (!·) = pause false m from flip_pause true m] at hh
    exact hh
  · exact h.no_peak m hk
end
end Burau4.Compass.Heights
