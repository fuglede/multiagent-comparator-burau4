import Proofs.CompassBandOutlier

/-! The line action and the transverse first derivative on the two-level subgroup. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

structure Vertex (f : F2) : Prop where
  base : V f = 1
  top : X f 0 1 = 0 ∧ X f 0 2 = 0
  side : X f 1 0 = 0 ∧ X f 2 0 = 0
  data : ∃ m n : ℤ, X f 0 0 = T (-m+n) ∧ D f 1 1 = m-9*n ∧ D f 1 2 = -12*n ∧
                   D f 2 1 = 6*n ∧ D f 2 2 = 8*n

theorem vertex_one : Vertex 1 := by
  refine ⟨V_one,by simp [X_one],by simp [X_one],0,0,?_⟩
  simp [X_one,D_one]

theorem Vertex.mul {f g : F2} (a : Vertex f) (b : Vertex g) : Vertex (f*g) := by
  obtain ⟨m,n,t,e,u,v,w⟩ := a.data
  obtain ⟨i,j,h,p,q,r,s⟩ := b.data
  have he : D (f*g) = D f + D g := by rw [D_mul,a.base,b.base,mul_one,one_mul]
  refine ⟨by rw [V_mul,a.base,b.base,mul_one],?_,?_,m+i,n+j,?_⟩
  · simp [X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.top.1,a.top.2,b.top.1,b.top.2]
  · simp [X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.side.1,a.side.2,b.side.1,b.side.2]
  · have hh : X (f*g) 0 0 = T (-m+n) * T (-i+j) := by
      simp only [zero_mul,add_zero,X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.top.1,a.top.2,t,h]
    rw [hh,← T_add,show -m+n+(-i+j) = -(m+i)+(n+j) by omega]
    simp only [he,Matrix.add_apply,e,u,v,w,p,q,r,s]
    exact ⟨trivial,by omega⟩

theorem vertex_zero (k : ℤ) : Vertex (generator 0 k) := by
  have he : generator 0 k = axisGen^k := by simp [generator]
  refine ⟨gen_value _ _,?_,?_,k,0,?_⟩ <;> simp [he,axis_matrix,axis_slope,diagonalStep,J0]

theorem vertex_one_gen (k : ℤ) : Vertex (generator 1 k) := by
  have he : X (generator 1 k) = refl * exch * diagonalStep k * (exch * refl) := by
    rw [generator,zpow_neg_one,zpow_one,X_mul,X_mul,axis_matrix,cross_X.1,cross_X.2]
  have hd : D (generator 1 k) = Linv * J0 k * L := by
    rw [gen_slope,zpow_neg_one,zpow_one,cross_V.1,cross_V.2]
  refine ⟨gen_value _ _,?_,?_,0,k,?_⟩
  · simp [he,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,refl,exch,diagonalStep]
  · simp [he,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,refl,exch,diagonalStep]
  · simp [he,hd,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,refl,exch,diagonalStep,Linv,J0,L]
    omega

end
end Burau4.Compass.Signal.Band
