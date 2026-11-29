import Proofs.ExteriorOddRationalPoint

/-! Odd-run detection at the rational specialization `t = 10`. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong

noncomputable section

/-- Magnitudes of the same parity may change freely. A change of parity
requires incoming cost at least one. -/
def PointAdmissible (previous b k : ℕ) : Prop :=
  magnitudeSign b = magnitudeSign previous ∨ 1 ≤ incomingCost previous b k

/-- A closed profile records the condition at every boundary, in action order. -/
abbrev PointProfile := RationalProfile PointAdmissible

theorem PointProfile.nil (b : ℕ) : PointProfile b [] b := RationalProfile.nil b

theorem PointProfile.cons {start previous b k : ℕ} {rest : List (ℕ × ℕ)}
    (tail : PointProfile start rest previous) (h : PointAdmissible previous b k) :
    PointProfile start ((b,k)::rest) b := RationalProfile.cons tail h

private abbrev x : ℚ := 1/10
private theorem pos_x : 0 < x := by norm_num
private def positivePoint : ℚˣ := Units.mk0 x pos_x.ne'

private theorem positive_point_step (previous b k : ℕ) (h : PointAdmissible previous b k) :
    -x ≤ pointCoupling positivePoint previous b k := by
  change -x ≤ pointCoupling x previous b k
  have hp := zpow_pos pos_x (incomingCost previous b k)
  rcases h with hsame | hcost
  · unfold pointCoupling
    rw [hsame, sign_square, Int.cast_one, one_mul]
    exact le_trans (neg_nonpos.mpr pos_x.le) hp.le
  · have hle := zpow_le_zpow_right_of_le_one₀ pos_x (by norm_num : x≤1) hcost
    rw [zpow_one] at hle
    have habs : |pointCoupling x previous b k| = x^(incomingCost previous b k) := by
      rw [pointCoupling, abs_mul, abs_of_pos hp]
      simp only [Int.cast_mul, magnitudeSign, Int.cast_pow, Int.cast_neg, Int.cast_one,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs] at hle
    exact (neg_le_neg hle).trans (neg_abs_le _)

/-- Every nonempty closed profile satisfying the rational cone criterion
is detected by specialization at `t = 10`. -/
theorem point_raw_ne_one (b : ℕ) (intervals : List (ℕ × ℕ))
    (hne : intervals≠[]) (h : PointProfile b intervals b) :
    ((intervals.map (fun p => run p.1 p.2)).prod)≠1 :=
  rationalPoint_raw_ne_one positivePoint (by norm_num [positivePoint]) positive_point_step
    b intervals hne h

theorem point_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator≠b.generator))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals≠[])
    (h : PointProfile b intervals b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x::xs)))≠1 :=
  rationalPoint_fold_ne_one_of_rotation positivePoint (by norm_num [positivePoint])
    positive_point_step x xs ha b intervals hne h hturns

end

end Burau4.ExteriorOddEndpoint
