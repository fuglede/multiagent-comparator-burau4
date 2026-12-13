import Proofs.CompassTerminal
import Proofs.CompassFlip

/-! Exact lowest term of the corner for any concatenation of PᵐQⁿ
with m ≥ 2. Interchanging P and Q also preserves nonvanishing. -/
namespace Burau4.Compass
open Matrix Polynomial
noncomputable section

theorem seeded_pack (m n : ℕ) : Seeded (pack m n) := by
  induction m with
  | zero =>
    simp only [pack,List.replicate_zero,List.nil_append]
    split
    · exact terminal_pair _
    · exact terminal_single _ (by assumption)
  | succ m ih =>
    exact ih.prepend [.one 0] (by decide)

theorem seeded_packed {l : List (ℕ × ℕ)} (h : l ≠ []) : Seeded (packed l) := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l p =>
    rw [show packed (l++[p]) = packed l ++ pack p.1 p.2 by simp [packed]]
    exact (seeded_pack _ _).prepend _ (packed_axis l)

def order (l : List (ℕ × ℕ)) := (l.filter (fun p => p.2 % 3 == 2)).length

theorem packed_drops (l : List (ℕ × ℕ)) : drops (packed l) = order l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have he : drops (packed (p::l)) = drops (pack p.1 p.2) + drops (packed l) := by
      simp [packed,drops]
    rw [he,ih]
    by_cases h : p.2 % 3 = 2 <;> simp [h,order,pack,drops,loss,Nat.add_comm]

theorem lowest_stretches (l : List (ℕ × ℕ)) :
    ∃ p : ℤ[X], pencil (stretches l) 0 0 = X ^ order l * p ∧ (p.coeff 0)^2 = 1 := by
  by_cases hn : l = []
  · subst l; exact ⟨1,by simp [stretches,pencil,order],by simp⟩
  obtain ⟨B,hB,hv⟩ := seeded_packed hn
  rw [packed_drops,packed_eq] at hB
  refine ⟨B 0 0,?_,?_⟩
  · simpa [base] using congrArg (fun Z : PM => Z 0 0) hB
  · rw [← const_apply]
    change ((const B).col 0 0)^2 = 1
    rcases hv with e|e <;> rw [e] <;> decide

theorem corner_stretches (l : List (ℕ × ℕ)) : pencil (stretches l) 0 0 ≠ 0 := by
  obtain ⟨p,hp,hn⟩ := lowest_stretches l
  rw [hp]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (by intro h; simp [h] at hn)

theorem corner_flipped_stretches (l : List (ℕ × ℕ)) :
    pencil (flip (stretches l)) 0 0 ≠ 0 :=
  fun h => corner_stretches l ((flip_corner _).mp h)

end
end Burau4.Compass
