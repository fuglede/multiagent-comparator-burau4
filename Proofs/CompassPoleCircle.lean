import Proofs.CompassPoleFill

/-! Encode the integral points on an Eisenstein norm circle by a bounded integer and one bit. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def radiusN (a : Eis) := Nat.sqrt ((4*(normE a).re/3).toNat)

theorem norm_square (a : Eis) :
    4*(normE a).re = 3*a.re^2 + (2*a.im+a.re)^2 := by
  simp [normE,Cusp.conj]
  ring

theorem radius_bound (a : Eis) : a.re.natAbs ≤ radiusN a := by
  rw [radiusN,Nat.le_sqrt']
  have h : 3*(a.re.natAbs:ℤ)^2 ≤ 4*(normE a).re := by
    rw [Int.natAbs_sq,norm_square]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have := (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<3)).mpr (by rwa [mul_comm] :
    (a.re.natAbs:ℤ)^2 * 3 ≤ 4*(normE a).re)
  rw [← Nat.cast_pow] at this
  omega

def upper (a : Eis) := decide (0 ≤ 2*a.im+a.re)

theorem circle_inj {a b : Eis} (h : normE a = normE b) (e : a.re = b.re)
    (s : upper a = upper b) : a=b := by
  have t := norm_square a
  rw [h,norm_square,e] at t
  have u : (2*a.im+b.re - (2*b.im+b.re))*(2*a.im+b.re+(2*b.im+b.re)) = 0 := by
    linear_combination -t
  rw [mul_eq_zero] at u
  simp [upper] at s
  exact QuadraticAlgebra.ext e (by omega)

def clip (r : ℕ) (x : ℤ) : Fin (2*r+1) :=
  ⟨min (x+r).toNat (2*r), by omega⟩

theorem clip_inj {r : ℕ} {a b : ℤ} (ha : a.natAbs ≤ r) (hb : b.natAbs ≤ r)
    (h : clip r a = clip r b) : a=b := by
  have := congrArg Fin.val h
  simp only [clip] at this
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
