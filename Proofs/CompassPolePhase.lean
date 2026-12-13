import Proofs.CompassPoleSixth

/-! The first derivative at minus one fixes the sixth-root phase of any unit value. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem coordinates (f : R) :
    (atSix f).re % 3 = (alt 0 f - alt 1 f) % 3 ∧
    (atSix f).im % 3 = (-alt 1 f) % 3 := by
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : LaurentPolynomial.C a = (a : R) := by simp
    rw [hc,map_intCast]
    have h (j : ℕ) : alt j (a:R) = a * alt j 1 := by
      simpa using (alt j).map_zsmul a 1
    rw [h,h,alt_one,alt_one]
    have hr : (a : Eis).re = a := by simp [Eis,Cusp.E]
    have hi : (a : Eis).im = 0 := by simp [Eis,Cusp.E]
    rw [hr,hi]; simp
  | h_add h g =>
    simp only [map_add,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    omega
  | h_C_mul_T n a ih =>
    rw [T_add,← mul_assoc,map_mul,at_pos,(alt_mul _ _).1,(alt_mul _ _).2.1,alt_T,alt_T]
    generalize LaurentPolynomial.C a*T (n:ℤ) = f at *
    simp [Cusp.s,parity]
    omega
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,at_neg,(alt_mul _ _).1,(alt_mul _ _).2.1,
      alt_T,alt_T]
    rw [show (1:Eis)-Cusp.s = ⟨1,-1⟩ by decide]
    generalize LaurentPolynomial.C a*T (-(n:ℤ)) = f at *
    simp [parity]
    omega

theorem normalized_one {f : R} (n : ℤ)
    (hu : atSix f*Cusp.conj (atSix f) = 1)
    (he : alt 0 f = parity n) (hl : alt 1 f = -n*parity n) :
    atSix (T n*f) = 1 := by
  have hp := square_sign (signs n)
  have hz : alt 0 (T n*f) = 1 := by rw [(alt_mul _ _).1,alt_T,he,pow_zero,mul_one,hp]
  have hs : alt 1 (T n*f) = 0 := by
    rw [(alt_mul _ _).2.1,alt_T,alt_T,he,hl]; ring
  obtain ⟨a,b⟩ := coordinates (T n*f)
  rw [hz,hs] at a
  rw [hs] at b
  apply force_one _ a b
  have ht : atSix (T n)*Cusp.conj (atSix (T n)) = 1 := by
    rw [← at_bar,invert_T,← map_mul,← T_add,add_neg_cancel,T_zero,map_one]
  rw [map_mul,map_mul]
  linear_combination atSix f * Cusp.conj (atSix f) * ht + hu

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
