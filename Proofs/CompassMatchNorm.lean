import Proofs.CompassMatchGood

/-! The Laurent norm is unchanged by both ways of crossing a fixed word. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

theorem norm_scale (p : ℤ[X]) (A : PM) : colNorm (p • A) = rating p * colNorm A := by
  simp only [colNorm,Matrix.smul_apply,smul_eq_mul]
  rw [← mul_add,show p * A 1 0 + X * (p * A 2 0) + (1+X)*(p * A 0 0) =
    p*(A 1 0 + X*A 2 0 + (1+X)*A 0 0) by ring]
  simp only [map_mul,LaurentNorm.norm,scalar_mul,rating]
  ring

theorem norm_lift (n : ℕ) (A : PM) : colNorm (lift n A) = colNorm A := by
  rw [lift,norm_scale,rating_pow,one_mul]

theorem some_cap (A : PM) : ∃ n, cap n A :=
  ⟨Finset.univ.sup (fun i : Fin 3 × Fin 3 => (A i.1 i.2).natDegree),fun i j =>
    Finset.le_sup (f := fun i : Fin 3 × Fin 3 => (A i.1 i.2).natDegree) (Finset.mem_univ (i,j))⟩

theorem norm_word (w : List Bool) (A : PM) : colNorm (pencil w * A) = colNorm A := by
  obtain ⟨n,hn⟩ := some_cap A
  apply mul_left_cancel₀ (pow_ne_zero (w.length+n+1) (left_ne_zero_of_mul_eq_one uz))
  rw [← energy_laurent (OpenSlot.prod_degree (pencil_degree w) hn),
    reflectM_mul (pencil_degree w) hn,OpenSlot.energy_path,map_mul,map_pow,incl_X,
    energy_laurent hn,← mul_assoc,← pow_add,Nat.add_assoc]

theorem norm_pull (w : List Bool) (A : PM) : colNorm (pull w * A) = colNorm A := by
  rw [← norm_word w,← mul_assoc,unpull,right_lift,one_mul,norm_lift]

def base := colNorm (OpenSlot.vec true)

theorem norm_vec (d : Bool) : colNorm (OpenSlot.vec d) = base := by
  apply mul_left_cancel₀ (pow_ne_zero (1+1 : ℕ) (left_ne_zero_of_mul_eq_one uz))
  rw [base,← energy_laurent (OpenSlot.vec_degree _),
    ← energy_laurent (OpenSlot.vec_degree _),OpenSlot.vec_energy,OpenSlot.vec_energy]

theorem norm_zero {A : PM} (h : colNorm A = 0) : ∀ i, A i 0 = 0 := by
  obtain ⟨n,hn⟩ := some_cap A
  apply energy_zero hn
  apply incl_injective
  rw [energy_laurent hn,h,map_zero,mul_zero]

theorem base_ne : base ≠ 0 := by
  intro h
  have := norm_zero (A := OpenSlot.vec true) h 0
  simp [OpenSlot.vec] at this

end
end Burau4.Compass.Match
