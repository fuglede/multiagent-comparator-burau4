import Proofs.CompassCuspTrace

/-! One width suffices for odd squares, by the clipped trace. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width word slots)

theorem gap_le {w : List Bool} (hs : Square w) (ho : w.length % 2 = 1)
    {d : Bool} {n : ℕ} {a b : List Bool} (he : w = a ++ (List.replicate n d ++ b)) :
    n ≤ a.length + b.length + 1 := by
  subst w
  have ht := hs.rotate List.isRotated_append
  rw [List.append_assoc] at ht
  simp only [List.length_append,List.length_replicate] at ho
  have hh {r : List Bool} (h : Square (List.replicate n true ++ r))
      (hr : r.length = a.length + b.length) : n ≤ a.length + b.length + 1 := by
    have hu := h.p_gap (by simp; omega)
    rw [← hr]
    exact hu.trans (low_link_le r (by
      intro hx
      have := h.defect.has_false
      simp [hx] at this))
  cases d
  · have := ht.flip_dir
    rw [show flip (List.replicate n false ++ (b++a)) =
        List.replicate n true ++ flip (b++a) by simp [flip]] at this
    exact hh this (by simp [flip,add_comm])
  · exact hh ht (by simp [add_comm])

theorem one_slot {l : List Cmd} (h : slots l = 1) :
    ∃ a b d m, Cmd.grow d m ∈ l ∧
      expand l = a ++ (List.replicate (3*m) d ++ b) ∧ word 0 l = a++b := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    cases c with
    | fixed d =>
      obtain ⟨a,b,e,m,hm,he,hu⟩ := ih h
      exact ⟨d::a,b,e,m,List.mem_cons_of_mem _ hm,congrArg (d :: ·) he,congrArg (d :: ·) hu⟩
    | grow d m =>
      have hz : slots l = 0 := by rw [slots] at h; omega
      have hc (r : List Cmd) (ht : slots r = 0) : expand r = word 0 r := by
        induction r with
        | nil => rfl
        | cons e r hy =>
          cases e
          · exact congrArg (_ :: ·) (hy ht)
          · simp [slots] at ht
      refine ⟨[],expand l,d,m,by simp,?_,?_⟩
      · simp [expand,Ray.shortWord]
      · simp [word,hc l hz]

theorem no_odd_square {l : List Cmd} (h : apart (l++l)) (hl : large (width l + 1) l)
    (ho : (expand l).length % 2 = 1) : ¬ Square (expand l) := by
  intro hs
  have ht := few_slots h hl hs ho
  obtain ⟨a,b,d,m,hm,he,hu⟩ := one_slot ht
  have := gap_le hs ho he
  have hw := hl d m hm
  rw [width,ht,hu,List.length_append] at hw
  omega

end
end Burau4.Compass.Cusp
