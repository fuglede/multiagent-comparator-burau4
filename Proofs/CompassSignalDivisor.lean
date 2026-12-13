import Proofs.CompassSignalProfile

/-! Combine the two coprime-over-Q factors without introducing denominators. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

def delta : R := T 1 - 1
def cyclo : R := 1 + T 1 + T 1 ^ 2
def mask : R := delta^4 * cyclo

theorem delta_ne : delta ≠ 0 := by
  intro h
  have he := congrArg (mom 1) h
  simp [delta,mom_t,m_one] at he

theorem delta_power (i : ℤ) : delta ∣ (T i : R) - 1 := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨f * T 1 + 1,?_⟩
    rw [T_add,mul_add,← mul_assoc,← h,delta]
    ring
  | pred n ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨(f - 1) * T (-1),?_⟩
    have hu : T 1 * T (-1) = (1 : R) := by rw [← T_add]; exact T_zero
    rw [sub_eq_add_neg (-(n:ℤ)),T_add,← mul_assoc,mul_sub,← h,delta]
    linear_combination hu

theorem delta_remainder (f : R) : delta ∣ f - (mom 0 f : R) := by
  induction f using LaurentPolynomial.induction_on' with
  | add x y h g =>
    rw [map_add,Int.cast_add,add_sub_add_comm]
    exact dvd_add h g
  | C_mul_T i a =>
    have ha : LaurentPolynomial.C a * T i = a • (T i : R) := by simp [zsmul_eq_mul]
    rw [ha,map_zsmul,mom_t,pow_zero,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,mul_one]
    simpa [mul_sub] using dvd_mul_of_dvd_right (delta_power i) (a : R)

theorem delta_iff (f : R) : delta ∣ f ↔ mom 0 f = 0 := by
  constructor
  · rintro ⟨q,rfl⟩
    rw [(moments_mul _ _).1]
    simp [delta,mom_t,m_zero]
  · intro h
    simpa [h] using delta_remainder f

theorem remove_cyclo {n : ℕ} {f : R} (h : delta^n ∣ cyclo*f) : delta^n ∣ f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hd : delta ∣ cyclo*f := dvd_trans (dvd_mul_right _ _) h
    rw [delta_iff,(moments_mul _ _).1] at hd
    have hc : mom 0 cyclo = 3 := by simp [cyclo,m_zero,mom_t,pow_two,(moments_mul _ _).1]
    rw [hc] at hd
    obtain ⟨q,rfl⟩ := (delta_iff f).mpr (by omega)
    rw [mul_left_comm,mul_dvd_mul_iff_left delta_ne] at h
    exact mul_dvd_mul_left _ (ih h)

theorem mask_dvd {f : R} (h : delta^4 ∣ f) (g : cyclo ∣ f) : mask ∣ f := by
  obtain ⟨q,rfl⟩ := g
  rw [mask,mul_comm]
  exact mul_dvd_mul_left _ (remove_cyclo h)

theorem mask_eq :
    mask = 1 - 3*T 1 + 3*T 1^2 - 2*T 1^3 + 3*T 1^4 - 3*T 1^5 + T 1^6 := by
  unfold mask delta cyclo
  ring

end
end Burau4.Compass.Signal
