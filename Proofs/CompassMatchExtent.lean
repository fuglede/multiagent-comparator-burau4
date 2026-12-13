import Proofs.CompassMatchDouble

/-! If the two extreme terms are nonzero, the two enlarged adjacent sums both fit within the fixed degree budget. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


variable {A B C D : PM} {r s n m a b c k j : ℕ}

theorem overlap_bound (ha : cap r A) (hb : cap s B) (h : lift n A = lift m B) (hn : A ≠ 0) :
    n ≤ m+s ∧ m ≤ n+r := by
  obtain ⟨i,l,t,ht⟩ := occupied (lift_ne n hn)
  have := ha.shift n i l t ht
  have := hb.shift m i l t (h ▸ ht)
  omega

theorem extremes (ha : cap r A) (hb : cap s B) (h : lift k (lift n A) = -lift m B) :
    (A = 0 ∧ B = 0) ∨ k+n ≤ m+s := by
  rw [lift_swap] at h
  by_cases hn : A = 0
  · rw [hn,lift_zero,eq_neg_iff_add_eq_zero,zero_add] at h
    exact .inl ⟨hn,by_contra fun ht => lift_ne m ht h⟩
  right
  have he : cap s (-B) := fun i j => by simpa using hb i j
  exact (overlap_bound ha he (by simpa only [lift,smul_neg] using h) hn).1

theorem axis_limit (g : Bool) (ha : cap r A) (hb : cap s B)
    (hl : n+cost g false b ≤ m+s ∧ m ≤ n+cost g false b+r)
    (hh : n+cost g false b+c ≤ m+a+s ∧ m+a ≤ n+cost g false b+c+r)
    (he : if g then lift k (lift (m+a) B) = -lift (n+cost g true b) A
      else lift k (lift (n+cost g true b+c) A) = -lift m B) :
    (A = 0 ∧ B = 0) ∨ (a+b+k ≤ r+s ∧ b+c+k ≤ r+s) := by
  cases g <;> simp [cost] at hl hh he
  · rcases extremes ha hb he with h|h
    · exact .inl h
    · right; omega
  · rcases extremes hb ha he with h|h
    · exact .inl h.symm
    · right; omega

end
end Burau4.Compass.Match
