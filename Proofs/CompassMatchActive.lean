import Proofs.CompassMatchRebuild

/-! In a minimal return both outer components survive projection onto the middle plane. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

open OpenSlot (MinimalLine Carries cube)

theorem erase {m : List Bool} (g : Bool)
    (h : part g false * (pencil m * OpenSlot.vec (!g)) = 0) :
    pencil (cube g ++ m ++ cube (!g)) = (X^3 : ℤ[X]) • pencil m := by
  cases g
  · exact Cusp.erase_qp h
  · exact OpenSlot.Carries.erase (m := m) h

theorem no_touch {l r m : List Bool} {g : Bool}
    (h : MinimalLine (l ++ (cube g ++ m ++ cube (!g)) ++ r))
    (hq : false ∈ l ∨ false ∈ r) :
    part g false * (pencil m * OpenSlot.vec (!g)) ≠ 0 := by
  intro he
  have ht := h.returns
  rw [Carries,pencil_append,pencil_append,erase g he,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm] at ht
  have hr : Carries (l ++ m ++ r) true := by
    rw [Carries,pencil_append,pencil_append]
    exact (smul_eq_zero.mp ht).resolve_left (pow_ne_zero _ X_ne_zero)
  have := h.shortest _ (by simp; tauto) hr (by simp; omega) (by simp; omega)
  simp [cube] at this
  omega

namespace Frame

variable {f : Frame} {a b c : ℕ}

theorem gap (h : MinimalLine (f.word a b c)) (hb : 0 < b) (hc : 0 < c) :
    part f.g false * (pencil f.w * OpenSlot.vec (!f.g)) ≠ 0 := by
  let l := f.front a ++ List.replicate (6*b-3) f.g
  let r := List.replicate (6*c-3) (!f.g) ++ f.z
  have he : f.word a b c = l ++ (cube f.g ++ f.w ++ cube (!f.g)) ++ r := by
    unfold word rear run
    rw [show 6*b = (6*b-3)+3 by omega,show 6*c = 3+(6*c-3) by omega]
    simp only [l,r,cube,List.replicate_add,List.append_assoc]
  rw [he] at h
  apply no_touch h
  cases hg : f.g
  · left; simp [l,hg]; omega
  · right; simp [r,hg]; omega

theorem live_of_minimal (h : MinimalLine (f.word a b c)) (hb : 0 < b) (hc : 0 < c) : f.live := by
  intro d
  rw [right]
  cases d
  · have hm : MinimalLine (OpenSlot.run (f.front a ++ run f.g b ++ f.w) (!f.g) (6*c) f.z) :=
      by simpa [word,rear,OpenSlot.run,run] using h
    intro he
    have hz : OpenSlot.off (!f.g) (OpenSlot.rightSide f.z) = 0 :=
      Cusp.miss_line (d := f.g) f.w (by rw [OpenSlot.off,mul_assoc,OpenSlot.right_pick])
        (OpenSlot.off_read (!f.g) (OpenSlot.rightSide f.z)) he
    exact hm.plane (by omega) (by simp [OpenSlot.size,hz])
  · have he := OpenSlot.axis_pick (!f.g) (OpenSlot.rightSide f.z)
    rw [OpenSlot.right_pick] at he
    rw [show part (!f.g) true = OpenSlot.axis (!f.g) from rfl,he,
      mul_smul_comm,mul_smul_comm]
    exact smul_ne_zero (OpenSlot.read_right _ _) (gap h hb hc)



theorem shorten (h : MinimalLine (f.word (a+1) (b+1) (c+1)))
    (hl : f.long a b c) : False := by
  have hr := contract h.returns hl (live_of_minimal h (by omega) (by omega))
  have hb : 0 < b := by unfold long at hl; omega
  have hc : 0 < c := by unfold long at hl; omega
  have hq : false ∈ f.word a b c := by
    cases hg : f.g <;> simp [word,rear,run,hg,hb.ne',hc.ne']
  have hh (e : Bool) : (f.word a b c).count e ≤
      (f.word (a+1) (b+1) (c+1)).count e := by
    cases hg : f.g <;> cases e <;> simp [word,front,rear,run,hg,List.count_replicate] <;> omega
  have := h.shortest _ hq hr (hh false) (hh true)
  simp [word,front,rear,run] at this
  omega

theorem limit (h : MinimalLine (f.word a b c)) :
    min (6*a) (min (6*b) (6*c)) ≤ f.outer + 14 := by
  cases a <;> cases b <;> cases c <;> try omega
  exact le_of_not_gt fun hh => shorten h (by unfold long; omega)

end Frame
end
end Burau4.Compass.Match
