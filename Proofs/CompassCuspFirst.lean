import Proofs.CompassCuspPull

/-! The first selected run of a minimal return. A surviving line term would allow the first P block to grow freely. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width slots frameWord)
open OpenSlot (MinimalLine Carries)

theorem split_first {l : List Cmd} (hn : 0 < slots l) :
    ∃ u d m t, l = frameWord u ++ (.grow d m :: t) := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    cases c with
    | grow d m => exact ⟨[],d,m,l,rfl⟩
    | fixed b =>
      obtain ⟨u,d,m,t,rfl⟩ := ih hn
      exact ⟨b::u,d,m,t,rfl⟩

theorem clip_frame (u : List Bool) : clip (frameWord u) = pencil u := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [pencil_cons,← ih]; rfl

theorem expand_first (u : List Bool) (d : Bool) (m : ℕ) (t : List Cmd) :
    expand (frameWord u ++ (.grow d m :: t)) = OpenSlot.run u d (3*m) (expand t) := by
  rw [expand_append,fixed_frame]
  simp [expand,OpenSlot.run,Ray.shortWord]

theorem no_prefix {u r : List Bool} {n : ℕ}
    (h : MinimalLine (OpenSlot.run u true n r)) (hn : 0 < n) : ¬ Carries u true := by
  intro hu
  have he : planePart * pencil u = pencil u * planePart := by
    rw [planePart,sub_mul,mul_sub,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,hu.intertwine]
    rfl
  have hg : planePart * pencil (List.replicate n true) =
      pencil (List.replicate n true) * planePart := by
    have hc : Commute planePart (step X true) := by
      show _ * _ = _ * _
      rw [planePart,sub_mul,mul_sub,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,proj_left,proj_right]
    simpa [pencil] using (hc.pow_right n).eq
  have ht := h.returns
  rw [Carries,OpenSlot.run,pencil_append,pencil_append,← mul_assoc,← mul_assoc,← mul_assoc,
    he] at ht
  have hz : Carries (OpenSlot.run u true 0 r) true := by
    simp only [Carries,OpenSlot.run,List.replicate_zero,List.nil_append,pencil_append,
      ← mul_assoc,he]
    simp only [mul_assoc] at ht ⊢
    rw [← mul_assoc planePart,hg,mul_assoc] at ht
    rw [← mul_zero (pencil u),OpenSlot.cancel_prefix,← mul_zero (pencil _),
      OpenSlot.cancel_prefix] at ht
    rw [ht,mul_zero]
  exact hn.ne' (h.unique hn hz)


theorem picked (A : PM) :
    A * OpenSlot.vec true * pick = A * OpenSlot.vec true := by
  rw [mul_assoc,show OpenSlot.vec true * pick = OpenSlot.vec true by simp [OpenSlot.vec,pick]]

theorem clip_off {l : List Cmd} (h : Carries (expand l) true) (hl : large (width l + 3) l) :
    OpenSlot.off true (clip l * OpenSlot.vec true) = 0 := by
  have he : projector * OpenSlot.vec true = disc • OpenSlot.vec true := by
    simp [projector,OpenSlot.vec,disc]
    (repeat' apply And.intro) <;> ring
  rw [OpenSlot.off,show OpenSlot.axis true = projector from rfl,sub_mul,smul_mul_assoc,one_mul,
    ← mul_assoc,clip_intertwine h hl,show OpenSlot.axis true = projector from rfl,
    mul_assoc,he,mul_smul_comm,sub_self]

theorem killed {l : List Cmd} (h : MinimalLine (expand l))
    (hn : 0 < slots l) (hl : large (width l + 3) l) :
    clip l * OpenSlot.vec true = 0 := by
  have he := clip_off h.returns hl
  obtain ⟨u,d,m,t,rfl⟩ := split_first hn
  have hg := hl d m (by simp)
  rw [expand_first] at h
  rw [clip_append,clip_frame,clip,mul_assoc,mul_assoc] at he ⊢
  cases d
  · have hh : OpenSlot.read false (runBase false * (clip t * OpenSlot.vec true)) = 0 :=
      OpenSlot.off_read false _
    rw [miss_line u (by rw [mul_assoc,picked]) hh he,mul_zero]
  · have hp := OpenSlot.axis_pick true (clip t * OpenSlot.vec true)
    rw [picked] at hp
    rw [show runBase true = OpenSlot.axis true from rfl,hp,mul_smul_comm] at he ⊢
    rw [OpenSlot.off,mul_smul_comm] at he
    have hu := no_prefix h (by omega)
    rw [(smul_eq_zero.mp he).resolve_right hu,zero_smul]
end
end Burau4.Compass.Cusp
