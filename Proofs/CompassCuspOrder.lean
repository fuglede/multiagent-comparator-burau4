import Proofs.CompassCuspInfinite

/-! The first nonzero coefficient of a clipped bridge determines the exact order for all sufficiently large independent powers. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width)

def clipped (a b : Bool) (l : List Cmd) := (edge a * clip l * edge b) 0 0
def order (a b : Bool) (l : List Cmd) := (clipped a b l).natTrailingDegree

def stable (a b : Bool) (l : List Cmd) :=
  clipped a b l ≠ 0 ∧ large (order a b l + 1) l

variable {a b : Bool} {l : List Cmd} {k : ℕ}

theorem order_iff (h : large k l) :
    X^k ∣ bridge a b (expand l) ↔ X^k ∣ clipped a b l := by
  obtain ⟨c,hc,ht⟩ := cut_unit h
  have he := (((Trunc.refl k (edge a)).mul ht).mul (Trunc.refl k (edge b))).entry 0 0
  rw [mul_smul_comm,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul] at he
  change X^k ∣ c * bridge a b (expand l) - clipped a b l at he
  exact ⟨fun hv => (dvd_sub_right (dvd_mul_of_dvd_right hv c)).mp he,
    fun hv => hc.pow_left.dvd_of_dvd_mul_left ((dvd_sub_left hv).mp he)⟩

theorem stable.exact (h : stable a b l) :
    bridge a b (expand l) ≠ 0 ∧ low a b (expand l) = order a b l := by
  have hn : ¬ X^(order a b l+1) ∣ bridge a b (expand l) := by
    intro he
    have hh := le_natTrailingDegree h.1 (X_pow_dvd_iff.mp ((order_iff h.2).mp he))
    exact Nat.not_succ_le_self _ hh
  have hb : bridge a b (expand l) ≠ 0 := fun hz => hn (hz ▸ dvd_zero _)
  have ht : large (order a b l) l := fun d m hm => Nat.le_of_succ_le (h.2 d m hm)
  refine ⟨hb,le_antisymm (le_of_not_gt fun hh =>
    hn (dvd_trans (pow_dvd_pow X hh) (low_dvd _ _ _))) ?_⟩
  apply le_natTrailingDegree hb
  apply X_pow_dvd_iff.mp
  apply (order_iff ht).mpr
  exact X_pow_dvd_iff.mpr fun _ hv => coeff_eq_zero_of_lt_natTrailingDegree hv


def pad (l : List Cmd) := (.grow true 1 :: l) ++ [.grow true 1]

theorem order_le (l : List Cmd) : order false false l ≤ width l + 2 := by
  have he : clipped false false l = (clip (.grow true 1 :: l)).trace := by
    rw [clip,show runBase true = projector from rfl,proj_trace]
    rfl
  rw [order,he]
  refine (natTrailingDegree_le_natDegree _).trans ?_
  have hw : width (.grow true 1 :: l) = width l + 2 := by
    simp [width,Ray.word,Ray.slots]
    omega
  rw [← hw]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => clip_degree _ i i

theorem pad_stable (h : apart (pad l)) (hl : large (width l + 3) l) :
    stable false false l := by
  have hh := h.clip_ne 0 0
  rw [pad,clip_append,clip,clip,clip,mul_one] at hh
  exact ⟨hh,fun d m hm => by have := hl d m hm; have := order_le l; omega⟩

theorem pad_low (h : apart (pad l)) (hl : large (width l + 3) l) :
    low false false (expand l) ≤ width l + 2 :=
  (pad_stable h hl).exact.2.le.trans (order_le l)
end
end Burau4.Compass.Cusp
