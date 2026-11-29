import Proofs.ExteriorOddPositivePoint

/-! At `t = -10` the sign of the coupling depends on the run index. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong

noncomputable section

private theorem magnitude_sign_zpow (b : ℕ) :
    (magnitudeSign b : ℚ) = (-1 : ℚ)^((b : ℤ)+1) := by
  simp [magnitudeSign, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_natCast, pow_succ]

private theorem coupling_sign (previous b k : ℕ) :
    (↑(magnitudeSign b*magnitudeSign previous) : ℚ)*(-1 : ℚ)^(incomingCost previous b k) =
      -((-1 : ℚ)^k) := by
  have h₁ : (-1 : ℚ)≠0 := by norm_num
  rw [Int.cast_mul, magnitude_sign_zpow, magnitude_sign_zpow, ← zpow_add₀ h₁, ← zpow_add₀ h₁]
  rw [show ((b : ℤ)+1)+((previous : ℤ)+1)+incomingCost previous b k =
    1+(k : ℤ)+2*((previous : ℤ)+k+1) by unfold incomingCost; omega]
  rw [zpow_add₀ h₁, zpow_mul (-1 : ℚ) 2, show (-1 : ℚ)^(2 : ℤ)=1 by norm_num,
    one_zpow, mul_one, zpow_add₀ h₁, zpow_one, zpow_natCast, neg_one_mul]

/-- Reversing the sign of the parameter transfers the coupling sign from
the change in magnitude parity to the parity of the negative run index. -/
theorem pointCoupling_neg (z : ℚ) (previous b k : ℕ) :
    pointCoupling (-z) previous b k =
      -((-1 : ℚ)^k)*z^(incomingCost previous b k) := by
  unfold pointCoupling
  rw [show -z = (-1)*z by ring, mul_zpow, ← mul_assoc, coupling_sign]

/-- A run of length three modulo four allows any incoming cost. The
remaining odd runs require cost at least one. -/
def NegativePointAdmissible (previous b k : ℕ) : Prop :=
  k%2=1 ∨ 1 ≤ incomingCost previous b k

abbrev NegativePointProfile := RationalProfile NegativePointAdmissible

private abbrev radius : ℚ := 1/10
private theorem radius_pos : 0 < radius := by norm_num
/-- The inverse parameter for specialization at `t = -10`. -/
def negativePoint : ℚˣ := Units.mk0 (-radius) (by norm_num)

private theorem negative_point_step (previous b k : ℕ) (h : NegativePointAdmissible previous b k) :
    -radius ≤ pointCoupling negativePoint previous b k := by
  change -radius ≤ pointCoupling (-radius) previous b k
  rw [pointCoupling_neg]
  have hp := zpow_pos radius_pos (incomingCost previous b k)
  rcases h with hodd | hcost
  · rw [(Nat.odd_iff.mpr hodd).neg_one_pow, neg_neg, one_mul]
    exact le_trans (neg_nonpos.mpr radius_pos.le) hp.le
  · have hle := zpow_le_zpow_right_of_le_one₀ radius_pos (by norm_num : radius≤1) hcost
    rw [zpow_one] at hle
    have habs : |-((-1 : ℚ)^k)*radius^(incomingCost previous b k)| =
        radius^(incomingCost previous b k) := by
      simp only [abs_mul, abs_neg, abs_pow, abs_one, one_pow, one_mul, abs_of_pos hp]
    rw [← habs] at hle
    exact (neg_le_neg hle).trans (neg_abs_le _)

/-- Detect a closed odd-run profile by specialization at `t = -10`. -/
theorem negativePoint_raw_ne_one (b : ℕ) (intervals : List (ℕ × ℕ))
    (hne : intervals≠[]) (h : NegativePointProfile b intervals b) :
    ((intervals.map (fun p => run p.1 p.2)).prod)≠1 :=
  rationalPoint_raw_ne_one negativePoint (by norm_num [negativePoint]) negative_point_step
    b intervals hne h

theorem negativePoint_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator≠b.generator))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals≠[])
    (h : NegativePointProfile b intervals b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x::xs)))≠1 :=
  rationalPoint_fold_ne_one_of_rotation negativePoint (by norm_num [negativePoint])
    negative_point_step x xs ha b intervals hne h hturns

end

end Burau4.ExteriorOddEndpoint
