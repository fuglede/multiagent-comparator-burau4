import Proofs.CompassCuspAlternation

/-! Length bounds for any two disjoint constant blocks of a minimal return, with arbitrary residues. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width slots frameWord)
open OpenSlot (MinimalLine)

def block (d : Bool) (a : ℕ) : List Cmd :=
  .grow d (a/3) :: frameWord (List.replicate (a%3) d)

theorem expand_block (d : Bool) (a : ℕ) : expand (block d a) = List.replicate a d := by
  rw [block,show expand (.grow d (a/3) :: _) =
    List.replicate (3*(a/3)) d ++ expand (frameWord (List.replicate (a%3) d)) by
      simp [expand,Ray.shortWord],fixed_frame,List.replicate_append_replicate,Nat.div_add_mod]

theorem frame_slots (v : List Bool) : slots (frameWord v) = 0 := by
  induction v <;> simp_all [frameWord,slots]

theorem block_slots (d : Bool) (a : ℕ) : slots (block d a) = 1 := by
  simp [block,slots,frame_slots]

theorem block_width (d : Bool) (a : ℕ) : width (block d a) = a%3 + 2 := by
  have he (v : List Bool) : Ray.word 0 (frameWord v) = v := by
    induction v <;> simp_all [frameWord,Ray.word]
  simp [width,block,Ray.word,he,slots,frame_slots]

theorem large_block (d : Bool) {n a : ℕ} (h : n ≤ 3*(a/3)) : large n (block d a) := by
  intro b m hm
  simp [block,frameWord] at hm
  rw [hm.2]
  exact h

theorem single_limit {w u v : List Bool} {d : Bool} {a : ℕ} (h : MinimalLine w)
    (he : w = u ++ List.replicate a d ++ v) : a ≤ u.length + v.length + 8 := by
  by_contra! hh
  let l := frameWord u ++ block d a ++ frameWord v
  have hn : slots l = 1 := by
    simp [l,Ray.slots_append,frame_slots,block_slots]
  have hw : width l + 3 ≤ 3*(a/3) := by
    unfold l
    rw [Ray.framed_width,block_width]
    omega
  have ht : MinimalLine (expand l) := by
    simpa only [l,expand_append,fixed_frame,expand_block,← he] using h
  have := three ht (by omega) (large_append
    (large_append (large_frame _ _) (large_block d hw)) (large_frame _ _))
  omega


theorem pair_limit {w u v t : List Bool} {d e : Bool} {a b : ℕ} (h : MinimalLine w)
    (he : w = u ++ List.replicate a d ++ v ++ List.replicate b e ++ t) :
    let n := u.length + v.length + t.length
    min a b ≤ n + 12 ∧ a+b ≤ 3*n + 32 := by
  let n := u.length + v.length + t.length
  have hm : min a b ≤ n + 12 := by
    by_contra! hh
    let l := frameWord u ++ (block d a ++ frameWord v ++ block e b) ++ frameWord t
    have hn : slots l = 2 := by simp [l,Ray.slots_append,frame_slots,block_slots]
    have hw : width l + 3 ≤ 3*(a/3) ∧ width l + 3 ≤ 3*(b/3) := by
      have hv : width (frameWord v) = v.length := by
        simpa [frameWord,width,Ray.word,slots] using Ray.framed_width [] v []
      unfold l
      rw [Ray.framed_width,Ray.width_append,Ray.width_append,hv,block_width,block_width]
      unfold n at hh
      omega
    have ht : MinimalLine (expand l) := by
      rw [show expand l = w by simp [l,he,expand_append,fixed_frame,expand_block]]
      exact h
    have := three ht (by omega) (large_append
      (large_append (large_frame _ _) (large_append (large_append (large_block d hw.1)
        (large_frame _ _)) (large_block e hw.2))) (large_frame _ _))
    omega
  have ha := single_limit (u := u) (v := v ++ List.replicate b e ++ t) (a := a) (d := d) h
    (by simp [he])
  have hb := single_limit h he
  simp only [List.length_append,List.length_replicate] at ha hb
  refine ⟨hm,?_⟩
  unfold n at hm
  omega
end
end Burau4.Compass.Cusp
