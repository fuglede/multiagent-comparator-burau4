import Proofs.CompassCycle

/-! A necessary condition on proper intervals, allowing an arbitrary
number of normalized pairs and an arbitrary complementary word. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem seam_squared : seam * seam = scalar 2 := by
  simp [seam,scalar,Matrix.one_fin_three]
  (repeat' apply And.intro) <;> ring

private theorem seam_base : const (seam * base) = 0 := by
  rw [map_mul,const_seam]
  have he : const base = !![1,0,0;0,0,0;0,0,0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [const_apply,coeff_zero_eq_eval_zero,base]
  rw [he]
  decide

theorem interval_order {l r : List Bool} {a : ℕ} (h : pencil (l++r) = scalar a)
    (hne : r ≠ []) (hr : r.length ≤ a) :
    ∃ B, pencil l * base = (X^(a-r.length) : ℤ[X]) • B := by
  have hn : back r ≠ [] := by simpa [back] using hne
  obtain ⟨C,hC,_⟩ := factor (seam_const_zero hn)
  obtain ⟨D,hD,_⟩ := factor seam_base
  refine ⟨C*D,?_⟩
  apply smul_right_injective PM (pow_ne_zero 2 (X_ne_zero (R := ℤ)))
  dsimp only
  have hs : (X^2 : ℤ[X]) • (pencil l * base) =
      pencil l * seam * (seam * base) := by
    rw [← mul_assoc,mul_assoc (pencil l) seam seam,seam_squared,scalar,mul_smul_comm,mul_one,smul_mul_assoc]
  rw [hs,seam_shift h hr,hC,hD,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
      ← mul_smul (X : ℤ[X]),← pow_two,smul_comm]

theorem Realizes.interval {l r : List Bool} {a k : ℕ} {A : Plane}
    (ht : Realizes l k A) (h : pencil (l++r) = scalar a) (hne : r ≠ [])
    (hr : r.length + k + 2 ≤ a) : A = 0 := by
  obtain ⟨B,hB,hA⟩ := ht
  obtain ⟨C,hC⟩ := interval_order h hne (by omega)
  have he : base * B = (X^(a-r.length-k) : ℤ[X]) • C := by
    apply smul_right_injective PM (pow_ne_zero k (X_ne_zero (R := ℤ)))
    dsimp only
    rw [← hB,hC,← mul_smul,← pow_add,Nat.add_sub_of_le (by omega : k ≤ a-r.length)]
  have hb : const B = 0 := by
    apply Matrix.ext
    intro i j
    have hh := congrArg (fun Z : PM => Z i j) he
    rw [const_apply,Matrix.zero_apply,← X_dvd_iff]
    simp only [base,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul] at hh
    have hd : (X^2 : ℤ[X]) ∣ ![1,X,X] i * B i j := by
      rw [hh]
      exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
    rw [pow_two] at hd
    fin_cases i
    · simp at hd
      exact dvd_of_mul_right_dvd hd
    · exact (mul_dvd_mul_iff_left (X_ne_zero (R := ℤ))).mp hd
    · exact (mul_dvd_mul_iff_left (X_ne_zero (R := ℤ))).mp hd
  rw [hb,Matrix.zero_mul] at hA
  have hh : (!![1,0,0;0,0,1] : Matrix (Fin 2) (Fin 3) ℤ) * rail = 1 := by decide
  rw [← one_mul A,← hh,Matrix.mul_assoc,← hA,Matrix.mul_zero]

end
end Burau4.Compass
