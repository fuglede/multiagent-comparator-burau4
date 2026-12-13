import Proofs.CompassSlotAxis

/-! The polynomial pairing takes a line to the linear functional
defining its complementary plane. Thus the middle word transports
the planes whenever it transports the lines. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

theorem energy_path (m : List Bool) (U V : PM) :
    energy (pencil m * U) (reflectM m.length (pencil m) * V) = X^m.length * energy U V := by
  induction m with
  | nil =>
    have he : reflectM 0 1 = 1 := by
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [reflectM,Matrix.one_apply,h,reflect_one]
    rw [show pencil [] = 1 from rfl,List.length_nil,he,pow_zero,one_mul,one_mul,one_mul]
  | cons d m ih =>
    have hd (i j : Fin 3) : (step (X : ℤ[X]) d i j).natDegree ≤ 1 := by
      simpa [pencil] using pencil_degree [d] i j
    rw [pencil_cons,List.length_cons,add_comm m.length,reflectM_mul hd (pencil_degree m),
      mul_assoc,mul_assoc (reflectM 1 _),energy_step,ih,pow_add,pow_one,mul_assoc]

theorem energy_read (d : Bool) (A : PM) (n : ℕ) (hd : ∀ i j, (A i j).natDegree ≤ n) :
    energy (vec d) (reflectM n A) =
      (1+X^2) * reflect (n+1) (read d A) := by
  have hz (i : Fin 3) : reflect (n+1) (A i 0) = X * reflect n (A i 0) := by
    simpa [reflect_one,add_comm 1] using
      reflect_mul (1 : ℤ[X]) _ (F := 1) (by simp) (hd i 0)
  have hx (i : Fin 3) : reflect (n+1) (X * A i 0) = reflect n (A i 0) := by
    simpa [add_comm 1] using reflect_mul X _ natDegree_X.le (hd i 0)
  cases d <;> simp [read,energy,vec,reflectM,reflect_add,hz,hx] <;> ring

theorem energy_scale (p : ℤ[X]) (A B : PM) : energy (p • A) B = p * energy A B := by
  simp only [energy,Matrix.smul_apply,smul_eq_mul]
  ring

theorem kernel_of_image {m : List Bool} {b d : Bool}
    (h : disc • (pencil m * vec d) = read b (pencil m * vec d) • vec b)
    (A : PM) (hz : read d A = 0) : read b (pencil m * A) = 0 := by
  let n := Finset.univ.sup fun i : Fin 3 × Fin 3 => (A i.1 i.2).natDegree
  have hd (i j : Fin 3) : (A i j).natDegree ≤ n :=
    Finset.le_sup (f := fun i : Fin 3 × Fin 3 => (A i.1 i.2).natDegree) (Finset.mem_univ (i,j))
  have hp (i j : Fin 3) : ((pencil m * A) i j).natDegree ≤ m.length+n := by
    rw [Matrix.mul_apply]
    exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
      natDegree_mul_le.trans (Nat.add_le_add (pencil_degree m i k) (hd k j))
  have hn : read b (pencil m * vec d) ≠ 0 := by
    intro he
    have hh := h
    rw [he,zero_smul] at hh
    have := (smul_eq_zero.mp hh).resolve_left disc_ne
    exact vec_ne d ((cancel_prefix m).mp (this.trans (mul_zero _).symm))
  have he := energy_path m (vec d) (reflectM n A)
  rw [← reflectM_mul (pencil_degree m) hd,energy_read d A n hd,hz,reflect_zero,mul_zero,
    mul_zero] at he
  have hh := congrArg (disc * ·) he
  rw [← energy_scale,h,energy_scale,energy_read b _ _ hp,mul_zero] at hh
  have h1 : (1+X^2 : ℤ[X]) ≠ 0 := by intro e; simpa using congrArg (eval (0 : ℤ)) e
  have hv := (mul_eq_zero.mp hh).resolve_left hn
  simp [h1] at hv
  exact hv

theorem Carries.kernel {m : List Bool} {d : Bool} (h : Carries m d) (A : PM)
    (hz : read d A = 0) : read true (pencil m * A) = 0 :=
  kernel_of_image h.image A hz

end
end Burau4.Compass.OpenSlot
