import Proofs.CompassCuspBound

/-! A distinct cyclic chain also certifies a nonzero clipped trace. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width word slots)

theorem axes_length (l : List Cmd) : (axes l).length = slots l := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp [axes,slots,ih]

theorem rank_one (l : List Cmd) (h : apart l) :
    let A := top (axes l) * spec (pencil (word 0 l))
    A * A = A.trace • A := by
  obtain ⟨hr,hn⟩ := h
  generalize axes l = r at *
  obtain _|⟨x,r⟩ := r
  · contradiction
  obtain ⟨v,b,_,_,he⟩ := top_rep x r hr
  dsimp only
  rw [he,smul_mul_assoc,vecMulVec_mul,trace_smul,trace_vecMulVec]
  generalize dual v ᵥ* spec (pencil (word 0 l)) = u
  rw [smul_mul_assoc,mul_smul_comm,vecMulVec_mul_vecMulVec,vecMulVec_smul,dotProduct_comm u,
    smul_eq_mul,← mul_smul,← mul_smul,← mul_smul,mul_right_comm]

variable {l : List Cmd}

theorem apart.left (h : apart (l++l)) : apart l := by
  have hn := List.length_pos_iff.mpr h.2
  rw [axes_length,Ray.slots_append] at hn
  refine ⟨?_,List.length_pos_iff.mp (by rw [axes_length]; omega)⟩
  suffices hh : ∃ r, axes (l++l) = axes l ++ r by
    obtain ⟨r,hr⟩ := hh
    have hu := h.1
    rw [hr] at hu
    exact ⟨fun x hx => hu.1 _ (List.mem_append_left _ hx), (List.isChain_append.mp hu.2).1⟩
  have hx (u : List Cmd) : ∃ r, axes (u++l) = axes u ++ r := by
    induction u with
    | nil => exact ⟨axes l,rfl⟩
    | cons c u ih =>
      obtain ⟨r,hr⟩ := ih
      cases c with
      | fixed d => exact ⟨r.map (shift d),by simp [axes,hr]⟩
      | grow d m => exact ⟨r,by simp [axes,hr]⟩
  exact hx l

theorem clip_trace (h : apart (l++l)) : (clip l).trace ≠ 0 := by
  intro hz
  have ht := rank_one l h.left
  dsimp only at ht
  obtain ⟨c,hc⟩ := top_clip l
  have he : c ≠ 0 := by
    intro hh
    have hn := top_ne h.left.1 h.left.2 (word 0 l) 0 0
    rw [hc,hh,zero_smul] at hn
    exact hn rfl
  have hv : (spec (clip l)).trace = 0 := by
    have he := congrArg ev hz
    simpa [spec,Matrix.trace,Matrix.diag_apply] using he
  rw [hc,trace_smul,hv,smul_zero,zero_smul,smul_mul_assoc,mul_smul_comm] at ht
  have hu := top_ne h.1 h.2 (word 0 (l++l)) 0 0
  obtain ⟨d,hd⟩ := top_clip (l++l)
  rw [hd,clip_append,map_mul] at hu
  rw [smul_eq_zero] at ht
  rw [(smul_eq_zero.mp (ht.resolve_left he)).resolve_left he,smul_zero] at hu
  exact hu rfl


theorem trace_bound (h : apart (l++l)) (hl : large (width l + 1) l)
    (hs : Square (expand l)) (ho : (expand l).length % 2 = 1) : high (expand l) ≤ width l := by
  by_contra! hh
  obtain ⟨c,U,hu⟩ := cut hl
  have he := congrArg Matrix.trace hu
  rw [trace_sub,trace_smul,trace_smul,(trace_iff hs.closed ho).mpr hs.eq,
    smul_eq_mul,smul_eq_mul] at he
  have hd : (clip l).trace.natDegree ≤ width l :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => clip_degree l i i
  exact clip_trace h (clip_small (Nat.lt_succ_of_le hd) ⟨_,he⟩ (dvd_mul_of_dvd_right
    (pow_dvd_pow X hh) c))

theorem expanded_length {n : ℕ} (h : large n l) :
    (word 0 l).length + slots l * n ≤ (expand l).length := by
  induction l with
  | nil => simp [word,slots]
  | cons c l ih =>
    have hh := ih (fun d m hm => h d m (List.mem_cons_of_mem _ hm))
    unfold expand at *
    cases c with
    | fixed d => simp only [word,slots,Ray.shortWord,List.length_cons]; omega
    | grow d m =>
      have := h d m (by simp)
      simp [word,slots,Ray.shortWord,Nat.succ_mul]
      omega

theorem few_slots (h : apart (l++l)) (hl : large (width l + 1) l)
    (hs : Square (expand l)) (ho : (expand l).length % 2 = 1) : slots l = 1 := by
  have ht := trace_bound h hl hs ho
  have hn := List.length_pos_iff.mpr h.left.2
  rw [axes_length] at hn
  have he := expanded_length hl
  have hc := hs.closed
  have hp := hs.flip_dir.eight (by simpa [flip] using ho)
  have heq : (flip (expand l)).count false = (expand l).count true :=
    List.count_map_of_injective _ (!·) (by decide) true
  unfold Closed at hc
  unfold high at ht
  by_contra! hh
  by_cases hu : 3 ≤ slots l
  · have := Nat.mul_le_mul_right (width l + 1) hu
    omega
  · rw [show slots l = 2 by omega] at he
    unfold width at he ht
    rw [heq] at hp
    omega
end
end Burau4.Compass.Cusp
