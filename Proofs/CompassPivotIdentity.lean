import Proofs.CompassPivotCuts

/-! Work with a shortest scalar word of zero winding. Every closed pivot path preserves this class. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

structure IdentityCycle (w : List Bool) : Prop where
  positive : 0 < w.count false
  equal : w.count true = w.count false
  eq : pencil w = scalar (w.count false)

variable {w v : List Bool}

theorem IdentityCycle.length (h : IdentityCycle w) : w.length = 2*w.count false := by
  have := counts w
  have := h.equal
  omega

theorem IdentityCycle.closed (h : IdentityCycle w) : Closed w := by
  rw [Closed,h.length,h.equal]
  omega

theorem identity_of_failure (hf : ¬ Faithful) : ∃ w, IdentityCycle w := by
  obtain ⟨l,hl,he⟩ := near_exchange hf
  let w := l ++ l
  have hw : pencil w = scalar (high l * 2) := by
    rw [pencil_append,← pow_two,(hl.square he).eq]
  have hi : high l * 2 ≤ w.length := by
    have := counts l
    simp only [w,List.length_append,high]
    omega
  have hh : (w ++ flip w).count false = w.length := by
    rw [List.count_append,(flip_counts w).1,counts]
  refine ⟨w++flip w,?_,?_,?_⟩
  · rw [hh]
    have := hl.data.2.2.1
    simp only [w,List.length_append]; omega
  · rw [hh,List.count_append,(flip_counts _).2,add_comm,counts]
  · rw [hh,pencil_append,hw,flip_scalar hw hi,scalar,scalar,scalar,
      smul_mul_assoc,one_mul,← mul_smul,← pow_add,Nat.add_sub_of_le hi]

theorem IdentityCycle.axis (h : IdentityCycle w) (d : Bool) : Match.sends w d d := by
  rw [Match.sends,h.eq,scalar,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

theorem IdentityCycle.pivot {a : Bool} {l : List Leg} (h : IdentityCycle (read a l)) :
    IdentityCycle (change a l) := by
  have hp := ((changed a l).sends_iff true true).mp (h.axis true)
  have hq := ((changed a l).sends_iff false false).mp (h.axis false)
  obtain ⟨k,hk⟩ := rigidity (A := pencil (change a l)) hp hq (controlled_word _) (cycles_word _)
  have he := ((circuit_iff _ _).mpr h.closed).shift.1
  have := h.length
  have := counts (change a l)
  have hl : (change a l).count true = (change a l).count false := by omega
  have hi : Match.lift 0 (pencil (change a l)) = Match.lift k (pencil []) := by
    simp [hk,Match.lift,show pencil [] = 1 from rfl,scalar]
  have hd := shift hi
  simp at hd
  refine ⟨List.count_pos_iff.mpr ((has a false l).mpr (List.count_pos_iff.mp h.positive)),hl,?_⟩
  rwa [show (change a l).count false = k by omega]

theorem IdentityCycle.turn (h : IdentityCycle w) (hr : w ~r v) : IdentityCycle v := by
  refine ⟨hr.perm.count_eq false ▸ h.positive,?_,?_⟩
  · rw [← hr.perm.count_eq,← hr.perm.count_eq,h.equal]
  · rw [← hr.perm.count_eq]
    exact scalar_rotate hr h.eq

theorem IdentityCycle.flipDir (h : IdentityCycle w) : IdentityCycle (flip w) := by
  have hh : (flip w).count false = w.count false := (flip_counts _).1.trans h.equal
  exact ⟨hh.symm ▸ h.positive,(flip_counts _).2.trans hh.symm,by
    rw [hh,flip_scalar h.eq (by have := h.length; omega),h.length,show
      2*w.count false - w.count false = w.count false by omega]⟩

theorem IdentityCycle.along (h : IdentityCycle w) (hr : Route true w v) : IdentityCycle v := by
  induction hr with
  | start => exact h
  | turn _ _ hg ih => exact ih.turn hg
  | flipDir _ ih => exact ih.flipDir
  | pivot _ ih => exact ih.pivot

end
end Burau4.Compass.Pivot
