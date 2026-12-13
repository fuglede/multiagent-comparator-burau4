import Proofs.CompassEnergy

/-! The middle coefficient of a polynomial times its reflection
counts squares. Over the integers, norm one forces a single term. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def mass (n : ℕ) (p : ℤ[X]) : ℤ := ∑ i ∈ Finset.range (n+1), (p.coeff i)^2

theorem mass_coeff (n : ℕ) (p : ℤ[X]) :
    (p * reflect n p).coeff n = mass n p := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * (reflect n p).coeff j)]
  apply Finset.sum_congr rfl
  intro i hi
  have he : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [coeff_reflect,revAt_le (Nat.sub_le n i),Nat.sub_sub_self he,pow_two]

variable {n : ℕ} {p : ℤ[X]}

theorem mass_pos (hd : p.natDegree ≤ n) (hp : p ≠ 0) : 0 < mass n p := by
  have he : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
  exact lt_of_lt_of_le (sq_pos_of_ne_zero he) (Finset.single_le_sum (f := fun i => p.coeff i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))

theorem mass_one (hd : p.natDegree ≤ n) (hp : p ≠ 0) (hm : mass n p = 1) :
    p = C (eval 1 p) * X^p.natDegree := by
  have hj : p.natDegree ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
  have he : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have ht := sq_pos_of_ne_zero he
  have hsum : ∑ i ∈ (Finset.range (n+1)).erase p.natDegree, (p.coeff i)^2 = 0 := by
    rw [Finset.sum_erase_eq_sub hj,← mass,hm]
    have hn := Finset.sum_nonneg (s := (Finset.range (n+1)).erase p.natDegree)
      (fun i _ => sq_nonneg (p.coeff i))
    rw [Finset.sum_erase_eq_sub hj,← mass,hm] at hn
    omega
  have hc : p = C (p.coeff p.natDegree) * X^p.natDegree := by
    ext i
    rw [coeff_C_mul_X_pow]
    split
    · congr
    · rename_i h
      by_cases hi : i ≤ n
      · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg (p.coeff j))).mp hsum _ (Finset.mem_erase.mpr
            ⟨h,Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩))
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hv := congrArg (eval (1 : ℤ)) hc
  simp at hv
  rw [hv]
  exact hc

end
end Burau4.Compass
