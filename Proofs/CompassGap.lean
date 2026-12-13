import Proofs.CompassPropagate

/-! A P gap strictly longer than the sum of the two neighboring
orders determines the order of the full entry. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

private theorem signed_dvd (n : ℕ) {f d : ℤ[X]} : d ∣ (-1)^n * f ↔ d ∣ f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,neg_one_mul,dvd_neg,ih]

variable {a b : Bool} {l r : List Bool} {d n : ℕ}

theorem Row.gap_bound (hs : Row a l d) {k : ℕ}
    (h : X^k ∣ bridge a b (join l n r)) (hk : k ≤ d+n) :
    k ≤ low a false l + low false b r := by
  have he := hs.compare_gap n b r
  have hd := dvd_trans (pow_dvd_pow X hk) he
  have hh := (dvd_sub_right (dvd_mul_of_dvd_right h disc)).mp hd
  rw [signed_dvd] at hh
  have hp := bridge_right_ne a l
  have hq := bridge_left_ne b r
  have hi := le_natTrailingDegree (mul_ne_zero hp hq) (X_pow_dvd_iff.mp hh)
  rwa [natTrailingDegree_mul hp hq] at hi

theorem Row.gap_zero (hs : Row a l d) (h : bridge a b (join l n r) = 0) :
    d+n ≤ low a false l + low false b r :=
  hs.gap_bound (by rw [h]; exact dvd_zero _) le_rfl

theorem Row.gap_long (hs : Row a l d) (hn : low a false l + low false b r < d+n) :
    bridge a b (join l n r) ≠ 0 ∧ low a b (join l n r) = low a false l + low false b r := by
  have hh : bridge a b (join l n r) ≠ 0 := fun e => hn.not_ge (hs.gap_zero e)
  refine ⟨hh,le_antisymm ?_ ?_⟩
  · by_contra! h
    have := hs.gap_bound (dvd_trans (pow_dvd_pow X h) (low_dvd _ _ _)) hn
    omega
  · let k := low a false l + low false b r
    have hd := dvd_trans (pow_dvd_pow X (show k ≤ d+n from hn.le)) (hs.compare_gap n b r)
    have hm : X^k ∣ bridge a false l * bridge false b r := by
      unfold k
      rw [pow_add]
      exact mul_dvd_mul (low_dvd _ _ _) (low_dvd _ _ _)
    have hf := (dvd_sub_left ((signed_dvd n).mpr hm)).mp hd
    exact le_natTrailingDegree hh (X_pow_dvd_iff.mp (cancel_disc hf))

theorem gap_long (hn : low a false l + low false b r < n) :
    bridge a b (l ++ List.replicate n true ++ r) ≠ 0 ∧
    low a b (l ++ List.replicate n true ++ r) = low a false l + low false b r :=
  (row_zero a l).gap_long (by simpa using hn)

end
end Burau4.Compass
