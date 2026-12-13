import Proofs.CompassPoleDigits

/-! Extend the phase to arbitrary exponents and normalize. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem Phase.inv {x : F2} {m n : ℤ} (h : Phase (Z x m) n) :
    Phase (Z x⁻¹ (-m)) (-n) := by
  have hc := adjoint x m 0 0
  have ha := adjoint x m 0 1
  have hb := adjoint x m 0 2
  have hd := adjoint x m 1 0
  have he := adjoint x m 2 0
  simp [coeff] at ha hb hc hd he
  have conj2 {a : Eis} (u : (2:Eis) ∣ a) : (2:Eis) ∣ Cusp.conj a := by
    simpa only [show Cusp.conj 2 = 2 by decide] using map_dvd Cusp.conj u
  constructor
  · rw [hc,← mult_star,← map_sub]
    simpa only [show Cusp.conj 4 = 4 by decide] using map_dvd Cusp.conj h.corner
  · rw [hd,show Z x⁻¹ (-m) 2 0 = -_ from neg_eq_iff_eq_neg.mp he]
    exact ⟨conj2 h.top.1,dvd_neg.mpr (conj2 h.top.2)⟩
  · rw [ha,hb]
    exact ⟨conj2 h.side.1,dvd_neg.mpr (conj2 h.side.2)⟩

theorem digits (i k : ℤ) : Phase (Z (generator i k) 0) (weight3 i*k) := by
  have h (k l : ℤ) : generator i (k+l) = generator i k*generator i l := by
    simp [generator,zpow_add,mul_assoc]
  induction k using Int.induction_on with
  | zero =>
    rw [show generator i 0 = 1 by simp [generator],plain_one,mul_zero]
    constructor <;> simp [mult_zero]
  | succ k ih =>
    rw [h,plain_mul,mul_add,mul_one]
    exact ih.mul (single_digit i)
  | pred k ih =>
    rw [sub_eq_add_neg,h,plain_mul,← gen_inv i 1,mul_add,mul_neg_one]
    simpa only [neg_zero] using ih.mul (single_digit i).inv

theorem phase_gen (i k : ℤ) : Phase (Z (generator i k) (rate i k)) (shift i k) := by
  have h : Phase (Z 1 (rate i k)) (rate i k) := by
    constructor <;> simp [Z_entry,X_one]
  have t := h.mul (digits i k)
  rw [← Z_mul,one_mul,add_zero] at t
  exact t

theorem phase_vertex {u : F2} {m : ℤ} (hu : u ∈ H) (e : Index u m) :
    Phase (Z u m) 0 := by
  have a := plane_data hu e
  constructor <;> simp [a.corner,a.top.1,a.top.2,a.side.1,a.side.2,mult_zero]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
