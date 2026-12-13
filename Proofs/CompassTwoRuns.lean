import Proofs.CompassEight

/-! The order between two long P gaps is at most two whenever
there are at most two Q runs in between. -/
namespace Burau4.Compass
open Matrix Polynomial
noncomputable section

def twoRuns (a n b : ℕ) := join (List.replicate a false) n (List.replicate b false)

theorem low_one_run (a : ℕ) : low false false (List.replicate a false) ≤ 1 := by
  by_contra! h
  have hd := dvd_trans (pow_dvd_pow X (show 2 ≤ _ from h)) (low_dvd _ _ _)
  obtain ⟨p,hp⟩ := hd
  have he : 2 * atTwo (bridge false false (List.replicate a false)) = 0 := by
    rw [hp,map_mul,map_pow,atTwo_X,← mul_assoc,show (2 : ZMod 8) * 2^2 = 0 by decide,zero_mul]
  rw [bridge_eight,show modEight (pencil (List.replicate a false)) = q8 ^ a by
      simp [pencil,modEight_step,q8]] at he
  obtain ⟨i,hi⟩ := cols_mem a
  rw [hi] at he
  exact (show 2 * (w8 ⬝ᵥ cols i) ≠ 0 by fin_cases i <;> decide) he

private theorem central (i : Fin 6) (j : Fin 4) (n : ℕ) (hn : n ≤ 2) :
    rows i ⬝ᵥ ((p8 ^ n) *ᵥ cols j) ≠ 0 := by
  have ht : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases ht with rfl|rfl|rfl
  · rw [pow_zero,one_mulVec]
    fin_cases i <;> fin_cases j <;> decide
  · rw [pow_one]
    fin_cases i <;> fin_cases j <;> decide
  · have he : p8 ^ 2 *ᵥ cols j = ![1,5,6,5] j • v8 := by
      fin_cases j <;> decide
    rw [he,dotProduct_smul]
    fin_cases i <;> fin_cases j <;> decide

theorem low_two_runs (a n b : ℕ) : low false false (twoRuns a n b) ≤ 2 := by
  by_cases hn : n ≤ 2
  · by_contra! h
    obtain ⟨p,hp⟩ := dvd_trans (pow_dvd_pow X (show 3 ≤ _ from h)) (low_dvd _ _ _)
    have he : atTwo (bridge false false (twoRuns a n b)) = 0 := by
      rw [hp,map_mul,map_pow,atTwo_X,show (2 : ZMod 8)^3 = 0 by decide,zero_mul]
    have hm : modEight (pencil (twoRuns a n b)) = q8^a * (p8^n * q8^b) := by
      simp [twoRuns,join,pencil,modEight_step,q8,p8]
    obtain ⟨i,hi⟩ := rows_mem a
    obtain ⟨j,hj⟩ := cols_mem b
    rw [bridge_eight,hm,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,hi,hj] at he
    exact central i j n hn he
  · have ha := low_one_run a
    have hb := low_one_run b
    have hh := gap_long (a := false) (b := false) (l := List.replicate a false)
      (r := List.replicate b false) (n := n) (by omega)
    rw [twoRuns,join,hh.2]
    omega

end
end Burau4.Compass
