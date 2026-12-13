import Proofs.CompassPoleReflected

/-! The transverse action of the whole vertex subgroup is diagonal modulo two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def diagonalTwo (A : Cusp.M) := (2:Eis) ∣ A 1 2 ∧ (2:Eis) ∣ A 2 1

theorem pair_even {i : ℤ} (h : i=0 ∨ i=1) (k : ℤ) :
    diagonalTwo (Z (generator i k) 0) := by
  rcases h with rfl|rfl
  · rw [show generator 0 k = axisGen^k by simp [generator]]
    simp [diagonalTwo,Z_entry,axis_matrix,diagonalStep]
  have he : X (generator 1 k) = refl * exch * diagonalStep k * (exch * refl) := by
    rw [generator,zpow_neg_one,zpow_one,X_mul,X_mul,axis_matrix,cross_X.1,cross_X.2]
  have p : atSix P = 2 := by simp only [P,Sides.S,map_sub,map_one,map_add,map_neg,at_pos,at_neg]; ring
  simp [diagonalTwo,Z_entry,mult_zero,he,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,
    dotProduct,refl,exch,diagonalStep,p]
  constructor <;> apply dvd_add <;> simp [mul_assoc]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem plane_even {u : F2} (h : u ∈ H) (n : ℤ) : diagonalTwo (Z u n) := by
  suffices hh : diagonalTwo (Z u 0) by
    have e (i j) : Z u n i j = mult n * Z u 0 i j := by simp [Z_entry,mult_zero]
    rw [diagonalTwo,e,e]
    exact ⟨dvd_mul_of_dvd_right hh.1 _,dvd_mul_of_dvd_right hh.2 _⟩
  obtain ⟨w,hw,rfl⟩ := h
  induction w with
  | nil => rw [show Y []=1 from map_one exchange,plain_one]; simp [diagonalTwo]
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    rw [out] at hw
    split at hw
    next hi =>
      have a := pair_even hi (sign d)
      have b := ih hw
      have side (j : Fin 3) (e : X (generator i (sign d)) j 0 = 0) :
          Z (generator i (sign d)) 0 j 0 = 0 := by simp [Z_entry,e]
      obtain ⟨e,f⟩ := (gen_vertex hi (sign d)).side
      rw [Y_cons,plain_mul]
      simp only [diagonalTwo,Matrix.mul_apply,Fin.sum_univ_three,side 1 e,side 2 f,zero_mul,zero_add]
      exact ⟨dvd_add (dvd_mul_of_dvd_right b.1 _) (dvd_mul_of_dvd_left a.1 _),
        dvd_add (dvd_mul_of_dvd_left a.2 _) (dvd_mul_of_dvd_right b.2 _)⟩
    next => contradiction

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
