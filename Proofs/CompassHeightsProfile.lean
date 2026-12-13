import Proofs.CompassHeightsWalk

/-! Hexagonal balance forces a span of at least five, independently of length. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open scoped Fin.CommRing
open Pivot

def Down (w : List Bool) (x : ℤ) := ∃ l r, w = l ++ false :: r ∧ rise l = x

variable {w : List Bool} {x k n : ℤ}

theorem Down.bounds (h : Down w x) (hb : Band n k w) :
    1 ≤ k+x ∧ k+x ≤ n := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  have hh := band_append.mp hb
  have := ((band_cons false).mp hh.2).2.start
  simp only [rise_Q,rise_nil] at this
  have := hh.1.finish
  omega

theorem down_crossing (ha : x ≤ k) (hb : k + rise w < x) : Down w (x-k) := by
  induction w generalizing k with
  | nil => simp at hb; omega
  | cons d w ih =>
    by_cases h : x ≤ k + rise [d]
    · have h' : k + rise [d] + rise w < x := by rw [add_assoc,← rise_append]; exact hb
      obtain ⟨l,r,he,hl⟩ := ih h h'
      refine ⟨d::l,r,congrArg (d :: ·) he,?_⟩
      change rise ([d]++l) = _
      rw [rise_append,hl]; omega
    · cases d
      · exact ⟨[],w,rfl,by simp at h ⊢; omega⟩
      · simp at h; omega

theorem mem_hex {i : Fin 6} :
    i ∈ Hex.path w ↔ ∃ x : ℤ, Down w x ∧ (x : Fin 6) = i := by
  constructor
  · induction w generalizing i with
    | nil => simp [Hex.path]
    | cons d w ih =>
      cases d
      · rw [Hex.path,List.mem_cons,List.mem_map]
        rintro (rfl | ⟨j,hj,rfl⟩)
        · exact ⟨0,⟨[],w,rfl,rise_nil⟩,Int.cast_zero⟩
        obtain ⟨x,⟨l,r,rfl,rfl⟩,rfl⟩ := ih hj
        exact ⟨_,⟨false::l,r,rfl,rfl⟩,by simp [show (5:Fin 6) = -1 from rfl,add_comm]⟩
      · rw [Hex.path,List.mem_map]
        rintro ⟨j,hj,rfl⟩
        obtain ⟨x,⟨l,r,rfl,rfl⟩,rfl⟩ := ih hj
        exact ⟨_,⟨true::l,r,rfl,rfl⟩,by simp [add_comm]⟩
  · rintro ⟨x,⟨l,r,rfl,rfl⟩,rfl⟩
    induction l with
    | nil => simp [Hex.path]
    | cons d l ih =>
      cases d
      · rw [List.cons_append,Hex.path,List.mem_cons,List.mem_map]
        exact .inr ⟨_,ih,by simp [show (5:Fin 6) = -1 from rfl,add_comm]⟩
      · rw [List.cons_append,Hex.path,List.mem_map]
        exact ⟨_,ih,by simp [add_comm]⟩


theorem Down.below (h : Down w x) (hz : rise w = 0) {y : ℤ}
    (hy : 0 < y) (hx : y ≤ x) : Down w y := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  rw [rise_append] at hz
  obtain ⟨u,v,he,hu⟩ := down_crossing hx (w := false::r) (by omega)
  exact ⟨l++u,v,by rw [he,List.append_assoc],by rw [rise_append,hu]; omega⟩

theorem at_least_five (hw : IdentityCycle w) (hb : Band n 0 w) : 5 ≤ n := by
  by_contra! h
  have bound (i : Fin 6) (hi : i ∈ Hex.path w) : 1 ≤ i.val ∧ i.val ≤ 4 := by
    obtain ⟨x,hx,rfl⟩ := mem_hex.mp hi
    have := hx.bounds hb
    rw [Fin.val_intCast]
    omega
  have h0 : (Hex.path w).count 0 = 0 :=
    List.count_eq_zero.mpr fun h => (by have := (bound _ h).1; contradiction)
  have h5 : (Hex.path w).count 5 = 0 :=
    List.count_eq_zero.mpr fun h => (by have := (bound _ h).2; contradiction)
  have he := (OpenSlot.carries_scalar hw.eq).balanced
  unfold Hex.Balanced Hex.h at he
  have h2 : (Hex.path w).count 2 = 0 := by omega
  have h4 : (Hex.path w).count 4 = 0 := by
    apply List.count_eq_zero.mpr
    intro hi
    obtain ⟨x,hx,he⟩ := mem_hex.mp hi
    have hh := congrArg Fin.val he
    rw [Fin.val_intCast] at hh
    have := hx.bounds hb
    change _ = 4 at hh
    exact List.count_eq_zero.mp h2 (mem_hex.mpr
      ⟨2,hx.below (level hw) (by decide) (by omega),by decide⟩)
  have h1 : (Hex.path w).count 1 = 0 := by omega
  obtain ⟨l,r,he⟩ := List.append_of_mem (List.count_pos_iff.mp hw.positive)
  have hd : Down w (rise l) := ⟨l,r,he,rfl⟩
  have := hd.bounds hb
  exact List.count_eq_zero.mp h1 (mem_hex.mpr
    ⟨1,hd.below (level hw) (by decide) (by omega),by decide⟩)
end
end Burau4.Compass.Heights
