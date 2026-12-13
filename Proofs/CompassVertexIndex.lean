import Proofs.CompassVertexMatch

/-! The line parameter and its image on the two types of intersection. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def Index (x : F2) (k : ℤ) := X x 0 0 = T (-k)

theorem index_one : Index 1 0 := by simp [Index,X_one]

theorem Index.mul {x y : F2} {k l : ℤ} (a : Index x k) (b : Index y l) (h : x ∈ H) :
    Index (x*y) (k+l) := by
  have t := (vertex_of_mem h).top
  unfold Index at *
  rw [X_mul,Matrix.mul_apply,Fin.sum_univ_three,t.1,t.2,zero_mul,zero_mul,add_zero,add_zero,
    a,b,← T_add,neg_add]

theorem Index.inv {x : F2} {k : ℤ} (a : Index x k) (h : x ∈ H) :
    Index x⁻¹ (-k) := by
  obtain ⟨l,b⟩ := scalar (vertex_of_mem (H.inv_mem h))
  have c := a.mul (show Index x⁻¹ l from b) h
  rw [mul_inv_cancel] at c
  have := T_inj ((show X 1 0 0 = T (-(k+l)) from c).symm.trans index_one)
  rw [show -k=l by omega]; exact b

theorem Index.zpow {x : F2} {k : ℤ} (a : Index x k) (h : x ∈ H) (n : ℤ) :
    Index (x^n) (k*n) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,mul_zero]; exact index_one
  | succ n ih =>
    rw [zpow_add_one,mul_add,mul_one]
    exact ih.mul a (H.zpow_mem h _)
  | pred n ih =>
    rw [zpow_sub_one,mul_sub,mul_one,sub_eq_add_neg]
    exact ih.mul (a.inv h) (H.zpow_mem h _)

theorem Index.related {x y : F2} {k : ℤ} (a : Index y k) (h : y ∈ H)
    (r : Related x y) : Index x k := by
  obtain ⟨u,hu,rfl⟩ := r
  obtain ⟨l,hl⟩ := scalar (vertex_of_mem hu)
  have b : Index u l := hl
  have c := (b.mul a hu).mul (b.inv hu) (H.mul_mem hu h)
  rwa [show l+k+ -l=k by omega] at c

theorem Index.nz {x : F2} {k : ℤ} (a : Index x k) (hk : k ≠ 0) : x ≠ 1 := by
  rintro rfl
  have := T_inj ((show X 1 0 0 = T (-k) from a).symm.trans index_one)
  omega

theorem index_color (d : Bool) : Index (color d) 1 := by
  simpa only [Index,zpow_one] using (color_data d 1).1

theorem index_loop : Index loop 2 := (index_color false).mul (index_color true) (color_mem _)

end
end Burau4.Compass.Signal.Band.Spectrum
