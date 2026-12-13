import Proofs.CompassPath

/-! A purely binary polynomial version of the odd-square criterion. -/
namespace Burau4.Compass
open ReflectionWords NormalizedReflectionFrame Polynomial
noncomputable section

private theorem left_cancel (i : Color) {A B : M}
    (h : frame i * A = frame i * B) : A = B := by
  have he := congrArg (fun Z => (frame i).adjugate * Z) h
  simp only [← mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,one_mul] at he
  exact smul_right_injective M (frame_det i) he

private theorem right_cancel (i : Color) {A B : M}
    (h : A * frame i = B * frame i) : A = B := by
  have he := congrArg (fun Z => Z * (frame i).adjugate) h
  simp only [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one] at he
  exact smul_right_injective M (frame_det i) he

def scalar (n : ℕ) : PM := (X^n : ℤ[X]) • (1 : PM)

private theorem lift_scalar (n : ℕ) : liftP (scalar n) = u^n • (1 : M) := by
  change (scalar n).map incl = _
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [h,scalar,incl_X]

theorem power_iff (i : Color) {l : List Bool} (h : Closed l) (k : ℕ) :
    eval (route i l)^k = 1 ↔ pencil l ^ k = scalar (high l * k) := by
  have he := transfer_pow i h k
  constructor
  · intro hx
    apply lift_injective
    apply left_cancel i
    rw [← he,hx,lift_scalar,Units.val_one,one_mul,mul_smul_comm,mul_one]
  · intro hx
    rw [hx,lift_scalar,mul_smul_comm,mul_one] at he
    apply Units.ext
    apply right_cancel i
    rw [Units.val_one,one_mul]
    exact smul_right_injective M (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz)) he

theorem faithful_iff_binary :
    Faithful ↔ ∀ l : List Bool, Closed l → 3 ≤ l.length → l.length % 2 = 1 →
      pencil l ^ 2 ≠ scalar (high l * 2) := by
  rw [faithful_iff_cyclic_odd_reflection_square]
  constructor
  · intro h l hc hn ho he
    obtain ⟨hr,_,hcy⟩ := List.isChain_append.mp (route_chain none l)
    have hh : (route none l).head? = [finish none l].head? := by
      rw [(closed_iff _ _).mp hc]
      cases l <;> first | rfl | simp at hn
    exact h _ hr (by rw [hh]; exact hcy) (by rwa [route_length]) (by rwa [route_length])
      ((power_iff none hc 2).mpr he)
  · intro h l hr hcy hn ho he
    obtain ⟨i,b,hb,rfl⟩ := encode_cycle hr hcy (by intro e; simp [e] at hn)
    have hc := (closed_iff _ _).mpr hb
    rw [route_length] at hn ho
    exact h b hc hn ho ((power_iff i hc 2).mp he)

end
end Burau4.Compass
