import Proofs.CompassCuspLong

/-! Fixed surroundings transfer the test by conjugating every label. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width frameWord)

theorem shift_inj (x y : Axis) (d : Bool) :
    (shift d x).label = (shift d y).label ↔ x.label = y.label := by
  have he (z : Axis) : (shift d z).label = step s d * z.label * invStep d := nilp_step _ _
  rw [he,he]
  refine ⟨fun h => ?_,by intro h; rw [h]⟩
  have hh := congrArg (fun A => invStep d * (A * step s d)) h
  simp only [mul_assoc,(inverse d).2,mul_one] at hh
  simpa only [← mul_assoc,(inverse d).2,one_mul] using hh

theorem shifted {l : List Axis} (h : reduced l) (d : Bool) : reduced (l.map (shift d)) := by
  refine ⟨List.forall_mem_map.mpr (fun x hx => h.1 x hx),?_⟩
  rw [List.isChain_map]
  simpa only [ne_eq,shift_inj] using h.2

theorem apart.framed {l : List Cmd} (h : apart l) (u v : List Bool) :
    apart (frameWord u ++ l ++ frameWord v) := by
  have he (q : List Cmd) : axes (q ++ frameWord v) = axes q := by
    induction q with
    | nil =>
      simp only [List.nil_append]
      induction v <;> simp_all [frameWord,axes]
    | cons c q ih => cases c <;> simp [axes,ih]
  unfold apart
  rw [he]
  induction u with
  | nil => exact h
  | cons d u ih =>
    rw [show frameWord (d::u) ++ l = .fixed d :: (frameWord u ++ l) from rfl,axes]
    exact ⟨shifted ih.1 d,by simp [ih.2]⟩

theorem fixed_frame (u : List Bool) : expand (frameWord u) = u := by
  induction u with
  | nil => rfl
  | cons d u ih => exact congrArg (d :: ·) ih

theorem large_frame (n : ℕ) (u : List Bool) : large n (frameWord u) := by
  intro d m hm
  simp [frameWord] at hm

theorem framed_full {l : List Cmd} (h : apart l) (u v : List Bool)
    (ht : large (u.length + width l + v.length + 1) l) :
    Ray.Full (pencil (u ++ expand l ++ v)) := by
  have hw := independent (h.framed u v) (by
    rw [Ray.framed_width]
    exact large_append (large_append (large_frame _ _) ht) (large_frame _ _))
  rwa [expand_append,expand_append,fixed_frame,fixed_frame] at hw

end
end Burau4.Compass.Cusp
