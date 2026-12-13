import Proofs.CompassPoleBound

/-! A multiplicative phase modulo four from the weighted three-cycle modulo two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def residues (d : ℤ) (x : Eis) := x.re%d=0 ∧ x.im%d=0

theorem residues_iff (d : ℤ) (x : Eis) : residues d x ↔ (d:Eis) ∣ x := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨s,e⟩ := Int.dvd_of_emod_eq_zero a
    obtain ⟨t,f⟩ := Int.dvd_of_emod_eq_zero b
    refine ⟨⟨s,t⟩,?_⟩
    ext <;> simp [e,f]
  · rintro ⟨y,rfl⟩
    simp [residues]

structure Phase (A : Cusp.M) (n : ℤ) : Prop where
  corner : (4:Eis) ∣ A 0 0 - mult n
  side : (2:Eis) ∣ A 1 0 ∧ (2:Eis) ∣ A 2 0
  top : (2:Eis) ∣ A 0 1 ∧ (2:Eis) ∣ A 0 2

theorem Phase.mul {A B : Cusp.M} {m n} (a : Phase A m) (b : Phase B n) :
    Phase (A*B) (m+n) := by
  constructor
  · have h (x y : Eis) (hx : (2:Eis) ∣ x) (hy : (2:Eis) ∣ y) : (4:Eis) ∣ x*y := by
      rw [show (4:Eis) = 2*2 by decide]; exact mul_dvd_mul hx hy
    rw [Matrix.mul_apply,Fin.sum_univ_three,mult_add]
    convert dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right b.corner (A 0 0))
      (dvd_mul_of_dvd_left a.corner (mult n))) (h _ _ a.top.1 b.side.1))
      (h _ _ a.top.2 b.side.2) using 1
    ring
  · constructor
    · rw [Matrix.mul_apply,Fin.sum_univ_three]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left a.side.1 _) (dvd_mul_of_dvd_right b.side.1 _))
        (dvd_mul_of_dvd_right b.side.2 _)
    · rw [Matrix.mul_apply,Fin.sum_univ_three]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left a.side.2 _) (dvd_mul_of_dvd_right b.side.1 _))
        (dvd_mul_of_dvd_right b.side.2 _)
  · constructor
    · rw [Matrix.mul_apply,Fin.sum_univ_three]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right b.top.1 _) (dvd_mul_of_dvd_left a.top.1 _))
        (dvd_mul_of_dvd_left a.top.2 _)
    · rw [Matrix.mul_apply,Fin.sum_univ_three]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right b.top.2 _) (dvd_mul_of_dvd_left a.top.1 _))
        (dvd_mul_of_dvd_left a.top.2 _)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
