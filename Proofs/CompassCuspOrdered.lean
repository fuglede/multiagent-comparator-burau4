import Proofs.CompassCuspErase

/-! No nonempty selection of long runs in the order Q* P* can occur in a minimal return. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width slots frameWord)
open OpenSlot (MinimalLine)

def pureP (l : List Cmd) := ∀ m, Cmd.grow false m ∉ l

def ordered (l : List Cmd) := ∀ u m t, l = u ++ (.grow true m :: t) → pureP t

variable {l : List Cmd}

theorem ordered.tail {c : Cmd} (h : ordered (c::l)) : ordered l :=
  fun u m t ht => h (c::u) m t (congrArg (c :: ·) ht)

theorem pure_image (h : pureP l) :
    ∃ (x : ℤ[X]) (u : List Bool), x ≠ 0 ∧
      clip l * OpenSlot.vec true = x • OpenSlot.rightSide u := by
  induction l with
  | nil => exact ⟨1,[],one_ne_zero,by simp [clip,OpenSlot.rightSide,pencil]⟩
  | cons c l ih =>
    obtain ⟨x,u,hx,he⟩ := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    cases c with
    | fixed d =>
      refine ⟨x,d::u,hx,?_⟩
      rw [clip,mul_assoc,he,mul_smul_comm,OpenSlot.rightSide,OpenSlot.rightSide,pencil_cons,mul_assoc]
    | grow d m =>
      cases d
      · exact (h m (by simp)).elim
      · refine ⟨x * OpenSlot.read true (OpenSlot.rightSide u),[],
          mul_ne_zero hx (OpenSlot.read_right _ _),?_⟩
        have hp := OpenSlot.axis_pick true (OpenSlot.rightSide u)
        rw [OpenSlot.right_pick] at hp
        rw [clip,mul_assoc,he,mul_smul_comm,show runBase true = OpenSlot.axis true from rfl,
          hp,← mul_smul,show OpenSlot.rightSide [] = OpenSlot.vec true by
            simp [OpenSlot.rightSide,pencil]]

theorem pure_ne (h : pureP l) : clip l * OpenSlot.vec true ≠ 0 := by
  obtain ⟨x,u,hx,he⟩ := pure_image h
  rw [he,OpenSlot.rightSide]
  intro hz
  have hh := (smul_eq_zero.mp hz).resolve_left hx
  exact OpenSlot.vec_ne true ((OpenSlot.cancel_prefix u).mp (hh.trans (mul_zero _).symm))

theorem no_slot (h : slots l = 0) : ∃ v, l = frameWord v := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons c l ih =>
    cases c with
    | fixed d =>
      obtain ⟨v,rfl⟩ := ih h
      exact ⟨d::v,rfl⟩
    | grow => simp [slots] at h


theorem survive_q {u : List Bool} {a : ℕ}
    (h : MinimalLine (u ++ (List.replicate a false ++ expand l))) (ha : 3 < a)
    (hl : large 4 l) (ht : clip l * OpenSlot.vec true ≠ 0) :
    qPlane * (clip l * OpenSlot.vec true) ≠ 0 := by
  intro he
  by_cases hn : slots l = 0
  · obtain ⟨v,rfl⟩ := no_slot hn
    rw [fixed_frame] at h
    rw [clip_frame] at he
    have hz : OpenSlot.off false (OpenSlot.rightSide v) = 0 := he
    exact h.plane (by omega) (by simp [OpenSlot.size,hz])
  obtain ⟨v,d,m,t,rfl⟩ := split_first (Nat.pos_of_ne_zero hn)
  have hm := hl d m (by simp)
  rw [clip_append,clip_frame,clip,mul_assoc,mul_assoc] at he ht
  cases d
  · have hb : OpenSlot.read false (runBase false * (clip t * OpenSlot.vec true)) = 0 :=
      OpenSlot.off_read false _
    have hz := miss_line (d := false) v (by rw [mul_assoc,picked]) hb he
    exact ht (by rw [hz,mul_zero])
  · have hp := OpenSlot.axis_pick true (clip t * OpenSlot.vec true)
    rw [picked] at hp
    rw [show runBase true = OpenSlot.axis true from rfl,hp,mul_smul_comm] at he ht
    rw [mul_smul_comm] at he
    rw [expand_first] at h
    have hh := no_pair (m := v) (a := a) (u := u) (b := 3*m) (v := expand t) h rfl ha (by omega)
    rw [(smul_eq_zero.mp he).resolve_right hh,zero_smul] at ht
    contradiction

theorem survive {u : List Bool} (h : MinimalLine (u ++ expand l)) (ho : ordered l)
    (hl : large 4 l) : clip l * OpenSlot.vec true ≠ 0 := by
  induction l generalizing u with
  | nil => simpa [clip] using OpenSlot.vec_ne true
  | cons c l ih =>
    have hh : large 4 l := fun d m hm => hl d m (List.mem_cons_of_mem _ hm)
    rw [show expand (c::l) = expand [c] ++ expand l from expand_append [c] l,
      ← List.append_assoc] at h
    have hg := ih h ho.tail hh
    cases c with
    | fixed d =>
      rw [clip,mul_assoc]
      intro he
      apply hg
      exact (OpenSlot.cancel_prefix [d]).mp (by simpa [pencil] using he)
    | grow d m =>
      cases d
      · rw [clip,mul_assoc]
        rw [List.append_assoc,show expand [Cmd.grow false m] = List.replicate (3*m) false by
          simp [expand,Ray.shortWord]] at h
        exact survive_q h (hl false m (by simp)) hh hg
      · apply pure_ne
        intro n hn
        exact ho [] m l rfl n (by simpa using hn)

theorem unordered (h : MinimalLine (expand l)) (hn : 0 < slots l)
    (hl : large (width l + 3) l) : ¬ ordered l := by
  intro ho
  have hw : 4 ≤ width l + 3 := by unfold width; omega
  exact survive (u := []) h ho (fun d m hm => hw.trans (hl d m hm)) (killed h hn hl)
end
end Burau4.Compass.Cusp
