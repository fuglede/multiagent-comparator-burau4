import Proofs.CompassPoleChord

/-! The determinant and one parity bit recover an arbitrary intervening vertex matrix. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

open scoped Cusp

theorem transport_unique {u v y : F2} {m k n : ℤ} (hu : u ∈ H) (hv : v ∈ H)
    (iu : Index u m) (iv : Index v k) (he : m%2 = k%2) (hy : external y n)
    (a : ∀ i, Z (u*y) (m+n) i 0 = Z (v*y) (k+n) i 0) : Z u m = Z v k := by
  have b : Z (u⁻¹*v) (-m+k) = 1 := by
    refine plane_rigid (H.mul_mem (H.inv_mem hu) hv)
      ((iu.inv hu).mul iv (H.inv_mem hu)) (by omega) hy ?_
    intro i
    rw [Z_mul,mul_assoc,← Z_mul]
    conv_lhs => rw [← one_mul (Z y n),← Z_cancel u m,mul_assoc,← Z_mul]
    simp only [Matrix.mul_apply,a]
  have h := congrArg (Z u m * ·) b
  rw [← Z_mul, mul_inv_cancel_left,show m+(-m+k)=k by omega,mul_one] at h
  exact h.symm

def fillings (x y : F2) : Set (Bool × Cusp.M) :=
  {p | ∃ u : F2, ∃ m : ℤ, u ∈ H ∧ Index u m ∧ accepts (vec (x⁻¹*(u*y))) ∧
        p = (decide (m%2=0),Z u m)}

def code (A B : Cusp.M) (p : Bool × Cusp.M) := (p.1,chord A (p.2*B))

theorem fixed_corner {u : F2} {m : ℤ} (hu : u ∈ H) (e : Index u m) (y : F2) (n : ℤ) :
    Z (u*y) (m+n) 0 0 = Z y n 0 0 := by
  have v := plane_data hu e
  rw [Z_mul]
  simp [Matrix.mul_apply,Fin.sum_univ_three,v.corner,v.top.1,v.top.2]

theorem code_norm {x y : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    {p : Bool × Cusp.M} (h : p ∈ fillings x y) :
    normE (code (Z x m) (Z y n) p).2 = normE (Z x m 0 0 - Z y n 0 0) := by
  obtain ⟨u,i,hu,iu,a,rfl⟩ := h
  have e := chord_norm tx ((tag_vertex hu iu).mul ty) a
  rw [fixed_corner hu iu,Z_mul] at e
  exact e

theorem code_inj {x y : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    (hx : external x m) (hy : external y n) :
    Set.InjOn (code (Z x m) (Z y n)) (fillings x y) := by
  rintro _ ⟨u,i,hu,iu,a,rfl⟩ _ ⟨v,j,hv,iv,b,rfl⟩ h
  simp only [code,Prod.mk.injEq] at h
  refine Prod.ext h.1 (transport_unique hu hv iu iv ?_ hy ?_)
  · have := h.1
    simp at this
    omega
  · apply chord_unique tx ((tag_vertex hu iu).mul ty) ((tag_vertex hv iv).mul ty) hx a b
    · rw [fixed_corner hu iu,fixed_corner hv iv]
    · rw [Z_mul,Z_mul]; exact h.2

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
