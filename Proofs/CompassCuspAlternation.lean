import Proofs.CompassCuspReverse

/-! A dominant selection must exhibit both changes of direction, in particular it has at least three slots. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width slots)
open OpenSlot (MinimalLine)

theorem slots_rev (l : List Cmd) : slots l.reverse = slots l := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp [slots,Ray.slots_append,ih]

theorem width_rev (l : List Cmd) : width l.reverse = width l := by
  have he : Ray.word 0 l.reverse = (Ray.word 0 l).reverse := by
    induction l with
    | nil => rfl
    | cons c l ih => cases c <;> simp [Ray.word_append,Ray.word,ih]
  rw [width,slots_rev,he,List.length_reverse]
  rfl

theorem expand_rev (l : List Cmd) : expand l.reverse = (expand l).reverse := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.reverse_cons,expand_append,ih]
    cases c <;> simp [expand,Ray.shortWord]

def pq (l : List Cmd) := ∃ u a v b t,
  l = u ++ (.grow true a :: (v ++ (.grow false b :: t)))

variable {l : List Cmd}

theorem pq_of_unordered (h : ¬ ordered l) : pq l := by
  unfold ordered pureP at h
  push Not at h
  obtain ⟨u,a,t,rfl,b,hb⟩ := h
  obtain ⟨v,r,rfl⟩ := List.append_of_mem hb
  exact ⟨u,a,v,b,r,rfl⟩

theorem turns (h : MinimalLine (expand l)) (hn : 0 < slots l)
    (hl : large (width l + 3) l) : pq l ∧ pq l.reverse := by
  refine ⟨pq_of_unordered (unordered h hn hl),pq_of_unordered (unordered ?_ ?_ ?_)⟩
  · rw [expand_rev]; exact reverse_minimal h
  · rwa [slots_rev]
  · rw [width_rev]
    exact fun d m hm => hl d m (List.mem_reverse.mp hm)


def directions : List Cmd → List Bool
  | [] => []
  | .fixed _ :: t => directions t
  | .grow d _ :: t => d :: directions t

theorem dirs_append (u v : List Cmd) : directions (u++v) = directions u ++ directions v := by
  induction u with
  | nil => rfl
  | cons c u ih => cases c <;> simp [directions,ih]

theorem dirs_rev (u : List Cmd) : directions u.reverse = (directions u).reverse := by
  induction u with
  | nil => rfl
  | cons c u ih => cases c <;> simp [dirs_append,directions,ih]

theorem dirs_length (u : List Cmd) : (directions u).length = slots u := by
  induction u with
  | nil => rfl
  | cons c u ih => cases c <;> simp [directions,slots,ih]

theorem pq.two (h : pq l) (hn : slots l ≤ 2) : directions l = [true,false] := by
  obtain ⟨u,a,v,b,t,rfl⟩ := h
  rw [← dirs_length,dirs_append,directions,dirs_append,directions] at hn
  simp only [List.length_append,List.length_cons] at hn
  rw [dirs_append,directions,dirs_append,directions,List.length_eq_zero_iff.mp
    (show (directions u).length = 0 by omega),List.length_eq_zero_iff.mp
    (show (directions v).length = 0 by omega),List.length_eq_zero_iff.mp
    (show (directions t).length = 0 by omega)]
  rfl

theorem three (h : MinimalLine (expand l)) (hn : 0 < slots l)
    (hl : large (width l + 3) l) : 3 ≤ slots l := by
  obtain ⟨ha,hb⟩ := turns h hn hl
  by_contra! hh
  have he := hb.two (by rw [slots_rev]; omega)
  rw [dirs_rev,ha.two (by omega)] at he
  contradiction
end
end Burau4.Compass.Cusp
