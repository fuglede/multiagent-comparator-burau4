import Proofs.CompassHeightsPositive

/-! The one-excursion case is precisely the positive monoid question. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

variable {s : List Piece} {u v : List Bool}

theorem image_iff (hp : 0 < (expand s).count false) (hz : rise (spine s) = 0) :
    image s = 1 ↔ IdentityCycle (expand s) := by
  have he : (expand s).count true = (expand s).count false := by
    have := rise_expand s
    rw [hz] at this
    unfold rise at this
    omega
  have := counts (expand s)
  have hc : Closed (expand s) := by unfold Closed; omega
  have ht := power_iff none hc 1
  rw [pow_one,pow_one,mul_one,show high (expand s) = (expand s).count false by
    unfold high; omega] at ht
  exact ⟨fun h => ⟨hp,he,ht.mp h⟩,fun h => ht.mpr h.eq⟩

@[simp] theorem spine_pairs (u : List Bool) (s : List Piece) :
    spine (pairs u ++ s) = spine s := by
  induction u with
  | nil => rfl
  | cons d u ih => exact ih

@[simp] theorem spine_loops (u : List Bool) : spine (pairs u) = [] := by
  simpa [spine] using spine_pairs u []

@[simp] theorem spine_excursion (u v : List Bool) : spine (excursion u v) = [true,false] := by
  simp [excursion,spine]

@[simp] theorem length_pairs (u : List Bool) (d : Bool) :
    (expand (pairs u)).count d = u.length := by
  induction u with
  | nil => simp [pairs,expand]
  | cons e u ih =>
    change (emit (.loop e) ++ expand (pairs u)).count d = _
    rw [List.count_append,ih]
    cases e <;> cases d <;> simp [emit,add_comm]

@[simp] theorem length_excursion (u v : List Bool) (d : Bool) :
    (expand (excursion u v)).count d = u.length + v.length + 3 := by
  cases d <;> simp [excursion,expand_cons,expand_append,emit]; omega

theorem positive_ne (hu : u ≠ []) : positive u ≠ 1 := by
  intro he
  have hw := (image_iff (s := pairs u) (by simpa using List.length_pos_iff.mpr hu)
    (by simp)).mp ((image_loops u).trans he)
  have hh : Band 2 1 (expand (pairs u)) := by
    simpa using (strip_iff (m := 0) (k := 0) (s := pairs u)).mpr (by simp)
  obtain ⟨d,r,rfl⟩ := List.exists_cons_of_ne_nil hu
  cases d
  · have hb := Band.rotate (w := [false]) (v := true::expand (pairs r)) hh (level hw)
    have h := at_least_five (hw.turn (List.isRotated_append (l := [false])
      (l' := true::expand (pairs r)))) (by simpa using hb : Band 2 0 _)
    omega
  · have hf := hw.flipDir
    have hb := Band.rotate (w := [false]) (v := true::flip (expand (pairs r))) hh.flipDir (level hf)
    have h := at_least_five (hf.turn (List.isRotated_append (l := [false])
      (l' := true::flip (expand (pairs r))))) (by simpa using hb : Band 2 0 _)
    omega

theorem excursion_iff (u v : List Bool) :
    IdentityCycle (expand (excursion u v)) ↔
      positive (true :: v ++ [true]) = positive (false :: u.reverse ++ [false]) := by
  rw [← excursion_eq,image_iff (by simp) (by simp)]

end
end Burau4.Compass.Heights
