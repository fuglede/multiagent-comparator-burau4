import Proofs.CompassVertexDigits

/-! Compute the first surviving pair for the nested word. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def core (l : List Bool) (j k : ℤ) := nest (l.map color) (generator j k)
def scale (j k : ℤ) := k*j*(j-1)

theorem scale_ne {j k : ℤ} (hj : j ≠ 0) (hh : j ≠ 1) (hk : k ≠ 0) :
    scale j k ≠ 0 := mul_ne_zero (mul_ne_zero hk hj) (sub_ne_zero.mpr hh)

private theorem update (A : Mat) (d : Bool) :
    let B := D (color d)*A-A*D (color d)
    (B 1 0,B 2 0) = evolve d (A 1 0,A 2 0) := by
  have he : D (color false) = J0 1 := by rw [← axis_slope,zpow_one]; rfl
  have ht : D (color true) = Linv * J0 (-1) * L := by
    change D (generator 1 (-1)) = _
    rw [gen_slope,zpow_one,zpow_neg_one,cross_V.1,cross_V.2]
  cases d <;> simp [evolve,he,ht,J0,Linv,L,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  all_goals (try constructor) <;> ring

theorem encoded (l : List Bool) (j k : ℤ) :
    ∃ A : Mat, Layer (core l j k) (l.length+1) A ∧
      A 1 0 = scale j k * (code j l).1 ∧ A 2 0 = scale j k * (code j l).2 := by
  induction l with
  | nil =>
    refine ⟨D (generator j k),layer_one (gen_value j k),?_,?_⟩
    · simp only [scale,code]
      linear_combination gen_projection j k - gen_bottom j k
    · rw [gen_bottom]; rfl
  | cons d l ih =>
    obtain ⟨A,h,u,v⟩ := ih
    refine ⟨_,h.step (vertex_of_mem (color_mem d)).base,?_⟩
    have hu := update A d
    rw [u,v] at hu
    cases d <;> simp only [code,evolve,Prod.mk.injEq] at hu ⊢
    all_goals rw [hu.1,hu.2]; constructor <;> ring

end
end Burau4.Compass.Signal.Band.Spectrum
