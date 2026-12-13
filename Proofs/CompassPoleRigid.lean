import Proofs.CompassPoleSpace

/-! Equal first coordinates off the unit circle imply equality of the whole column. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open scoped Cusp

theorem inner (x y : F2) (m n : ℤ) :
    (Z x⁻¹ (-m)*Z y n) 0 0 = Cusp.conj (Z x m 0 0)*Z y n 0 0 +
      Cusp.conj (Z x m 1 0)*Z y n 1 0 - Cusp.conj (Z x m 2 0)*Z y n 2 0 := by
  have he (j) : Z x⁻¹ (-m) 0 j = Cusp.conj (Z x m j 0) * coeff j := by
    simpa only [show coeff 0=1 from rfl,one_mul] using adjoint x m 0 j
  simp [Matrix.mul_apply,Fin.sum_univ_three,he,coeff,sub_eq_add_neg]

theorem length_one (x : F2) (m : ℤ) :
    Cusp.conj (Z x m 0 0)*Z x m 0 0 +
      Cusp.conj (Z x m 1 0)*Z x m 1 0 - Cusp.conj (Z x m 2 0)*Z x m 2 0 = 1 := by
  rw [← inner,Z_cancel]; rfl

theorem conjugate_twice (x : Eis) : Cusp.conj (Cusp.conj x) = x := by
  ext <;> simp [Cusp.conj]

theorem star_zero {a : Eis} (e : Cusp.conj a = 0) : a = 0 := by
  rw [← conjugate_twice a,e,map_zero]

theorem null_orthogonal {a b d f : Eis} (hn : Cusp.conj a*a ≠ Cusp.conj b*b)
    (e : Cusp.conj a*d = Cusp.conj b*f) (u : Cusp.conj d*d = Cusp.conj f*f) :
    d=0 ∧ f=0 := by
  have h := congrArg Cusp.conj e
  rw [map_mul,map_mul,conjugate_twice,conjugate_twice] at h
  have eq : Cusp.conj a*a*(Cusp.conj d*d) = Cusp.conj b*b*(Cusp.conj d*d) := by
    linear_combination a*Cusp.conj d*e + Cusp.conj b*f*h - Cusp.conj b*b*u
  have hz : Cusp.conj d*d = 0 := by
    by_contra ht; exact hn (mul_right_cancel₀ ht eq)
  have hy : Cusp.conj f*f = 0 := u.symm.trans hz
  exact ⟨(mul_eq_zero.mp hz).elim star_zero id,(mul_eq_zero.mp hy).elim star_zero id⟩

def external (x : F2) (m : ℤ) := Cusp.conj (Z x m 0 0)*Z x m 0 0 ≠ 1

theorem equal_column {x y : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    (ha : accepts (vec (x⁻¹*y))) (hr : Z x m 0 0 = Z y n 0 0) (hn : external x m) :
    ∀ i, Z x m i 0 = Z y n i 0 := by
  have a := length_one x m
  have b := length_one y n
  have c := (tx.inv.mul ty).corner ha
  rw [Z_mul,inner] at c
  rw [← hr] at b c
  have t := congrArg Cusp.conj c
  simp only [map_sub,map_add,map_mul,map_one,conjugate_twice] at t
  have u : Cusp.conj (Z x m 1 0)*Z x m 1 0 ≠ Cusp.conj (Z x m 2 0)*Z x m 2 0 := by
    intro e; exact hn (by linear_combination a - e)
  have e : Z x m 1 0 - Z y n 1 0 = 0 ∧ Z x m 2 0 - Z y n 2 0 = 0 := by
    apply null_orthogonal u
    · linear_combination a - c
    · rw [map_sub,map_sub]; linear_combination a + b - c - t
  intro i
  fin_cases i
  · exact hr
  · exact sub_eq_zero.mp e.1
  · exact sub_eq_zero.mp e.2

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
