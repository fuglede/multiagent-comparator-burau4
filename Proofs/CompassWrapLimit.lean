import Proofs.CompassWrapEdge

/-! The height increment is a multiple of 2k. At the endpoint
length 6k-3 this forces any wrapped residue to come from a word
of constant direction. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

theorem height_step (l : List Cmd) (k : ℕ) :
    ∃ d, high (word k l) = high (word 0 l) + 2*k*d := by
  suffices hh : ∃ d, (word k l).length + (word k l).count true =
      (word 0 l).length + (word 0 l).count true + 6*k*d by
    obtain ⟨d,hd⟩ := hh
    refine ⟨d,?_⟩
    rw [high,high,hd,show 6*k*d = 3*(2*k*d) by ring,Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  induction l with
  | nil => exact ⟨0,by simp [word]⟩
  | cons c l ih =>
    obtain ⟨d,hd⟩ := ih
    cases c with
    | fixed e => exact ⟨d,by cases e <;> simp [word] <;> omega⟩
    | grow e m =>
      cases e
      · exact ⟨d+m,by simp [word,List.count_replicate,mul_add,mul_assoc]; rw [mul_assoc] at hd; omega⟩
      · exact ⟨d+m+m,by simp [word,mul_add,mul_assoc]; rw [mul_assoc] at hd; omega⟩

theorem compare_heights {w : List Bool} {k a b d : ℕ}
    (hc : Closed w) (hl : w.length = 6*k-3) (hk : 0 < k)
    (he : a + 6*k*b = high w + 2*k*d) :
    (6*k = a+1 → w = List.replicate (3*(2*k-1)) false) ∧
    (6*k = a+2 → w = List.replicate (3*(2*k-1)) true) := by
  have hw : w.length + w.count true = 3*high w := by unfold Closed at hc; unfold high; omega
  have hn := counts w
  have hh : w.length = 3*(2*k-1) := by omega
  rw [← hh]
  have hb : 6*k*b = 2*k*(3*b) := by ring
  rw [hb] at he
  have hu (x y : ℕ) (h : x < y) : 2*k*x + 2*k ≤ 2*k*y := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2*k) h
  have ht := show d = 3*b+1 ∨ d = 3*b+2 ∨ d ≤ 3*b ∨ 3*b+2 < d by omega
  have ht1 : 2*k*(3*b+1) = 2*k*(3*b)+2*k := by ring
  have ht2 : 2*k*(3*b+2) = 2*k*(3*b)+4*k := by ring
  constructor <;> intro ha <;> apply List.eq_replicate_of_mem <;>
    intro e hm <;> apply Eq.symm <;> apply List.count_eq_length.mp _ e hm <;>
    rcases ht with h|h|h|h
  all_goals first
    | (subst d; omega)
    | (have := Nat.mul_le_mul_left (2*k) h; omega)
    | (have := hu _ _ h; omega)

end
end Burau4.Compass.Ray
