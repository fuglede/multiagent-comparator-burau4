import Proofs.CompassPoleLength

/-! A determinant of two transverse vectors lies on an explicit Eisenstein circle. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

open scoped Cusp

def chord (A B : Cusp.M) : Eis := A 1 0 * B 2 0 - A 2 0 * B 1 0

theorem gram (a b c d : Eis) :
    normE (a*d-b*c) = normE (Cusp.conj a*c-Cusp.conj b*d) -
      (normE a-normE b)*(normE c-normE d) := by
  simp only [normE,map_mul,map_sub,conjugate_twice]
  ring

theorem distance (a b : Eis) :
    normE (1-Cusp.conj a*b) - (1-normE a)*(1-normE b) = normE (a-b) := by
  simp only [normE,map_one,map_mul,map_sub,conjugate_twice]
  ring

theorem normal_length (x : F2) (m : ℤ) :
    normE (Z x m 1 0) - normE (Z x m 2 0) = 1 - normE (Z x m 0 0) := by
  unfold normE
  linear_combination length_one x m

theorem contact {x y : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    (a : accepts (vec (x⁻¹*y))) :
    Cusp.conj (Z x m 1 0)*Z y n 1 0 - Cusp.conj (Z x m 2 0)*Z y n 2 0 =
      1 - Cusp.conj (Z x m 0 0)*Z y n 0 0 := by
  have h := (tx.inv.mul ty).corner a
  rw [Z_mul,inner] at h
  linear_combination h

theorem chord_norm {x y : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    (a : accepts (vec (x⁻¹*y))) :
    normE (chord (Z x m) (Z y n)) = normE (Z x m 0 0 - Z y n 0 0) := by
  rw [chord,gram,normal_length,normal_length,contact tx ty a,distance]

theorem chord_unique {x y z : F2} {m n k : ℤ} (tx : Tag x m) (ty : Tag y n)
    (tz : Tag z k) (hx : external x m) (hy : accepts (vec (x⁻¹*y)))
    (hz : accepts (vec (x⁻¹*z))) (e : Z y n 0 0 = Z z k 0 0)
    (f : chord (Z x m) (Z y n) = chord (Z x m) (Z z k)) :
    ∀ i, Z y n i 0 = Z z k i 0 := by
  have d : normE (Z x m 1 0) - normE (Z x m 2 0) ≠ 0 := by
    rw [normal_length,sub_ne_zero]; exact Ne.symm hx
  have b := contact tx ty hy
  rw [e,← contact tx tz hz] at b
  unfold chord at f
  intro i
  fin_cases i
  · exact e
  · change Z y n 1 0 = Z z k 1 0
    apply mul_left_cancel₀ d
    unfold normE
    linear_combination Z x m 1 0*b + Cusp.conj (Z x m 2 0)*f
  · change Z y n 2 0 = Z z k 2 0
    apply mul_left_cancel₀ d
    unfold normE
    linear_combination Z x m 2 0*b + Cusp.conj (Z x m 1 0)*f

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
