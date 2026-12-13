import Proofs.CompassPoleMirror

/-! An evenness obstruction to transporting columns with an odd vertex exponent. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

open scoped Cusp

theorem det_odd {u : F2} {m : ℤ} (h : u ∈ H) (e : Index u m)
    (he : m%2 = 1) :
    Z u m 1 1 * Z u m 2 2 - Z u m 1 2 * Z u m 2 1 = -1 := by
  have a := congrArg atSix (plane_det (vertex_of_mem h) e)
  rw [map_sub,map_mul,map_mul] at a
  have b : mult m * mult m * mult m = -1 := by
    rw [← mult_add,← mult_add,mult_residue,show (m+m+m)%6=3 by omega]; decide
  simp only [Z_entry]
  change _ = mult m at a
  linear_combination mult m * mult m * a + b

theorem star_odd {u : F2} {m : ℤ} (h : u ∈ H) (e : Index u m)
    (he : m%2 = 1) :
    Cusp.conj (Z u m 2 2) = -Z u m 1 1 ∧ Cusp.conj (Z u m 2 1) = -Z u m 1 2 := by
  have v := plane_data h e
  have t := det_odd h e he
  have a := congrArg (fun M : Cusp.M => M 1 1) (Z_cancel u m)
  have b := congrArg (fun M : Cusp.M => M 1 2) (Z_cancel u m)
  have c := congrArg (fun M : Cusp.M => M 2 2) (Z_cancel u m)
  have d := congrArg (fun M : Cusp.M => M 2 1) (Z_cancel u m)
  have h₁ := adjoint u m 1 2
  have h₂ := adjoint u m 2 2
  simp [coeff] at h₁ h₂
  simp [Matrix.mul_apply,Fin.sum_univ_three,v.top.1,v.top.2,h₁,h₂] at a b c d
  constructor
  · linear_combination -Z u m 1 1*c + Z u m 1 2*d + Cusp.conj (Z u m 2 2)*t
  · linear_combination -Z u m 1 2*a + Z u m 1 1*b + Cusp.conj (Z u m 2 1)*t

def twisted (A B : Cusp.M) := A 0 0 = B 0 0 ∧
  -B 1 0 * Cusp.conj (A 2 0) - Cusp.conj (B 2 0) * A 1 0 =
   (Cusp.s-2)*(normE (B 1 0)-normE (B 2 0))

theorem odd_no {x y u : F2} {i j m : ℤ} (tx : Tag x i) (ty : Tag y j)
    (hx : external x i) (hy : external y j) (h : twisted (Z x i) (Z y j))
    (hu : u ∈ H) (e : Index u m) (hm : m%2=1) :
    ¬ accepts (vec (x⁻¹*u*y)) := by
  intro a
  rw [mul_assoc] at a
  have t := equal_column tx ((tag_vertex hu e).mul ty) a
    (h.1.trans (fixed_corner hu e y j).symm) hx
  rw [Z_mul] at t
  have v := plane_data hu e
  have b := t 1
  have c := t 2
  simp only [Matrix.mul_apply,Fin.sum_univ_three,v.side.1,v.side.2,zero_mul,zero_add] at b c
  have d := congrArg Cusp.conj c
  obtain ⟨p,q⟩ := star_odd hu e hm
  rw [map_add,map_mul,map_mul,p,q] at d
  have g : normE (Z y j 1 0)-normE (Z y j 2 0) ≠ 0 := by
    rw [normal_length,sub_ne_zero]; exact Ne.symm hy
  have r : Z u m 1 2 = Cusp.s-2 := by
    apply mul_right_cancel₀ g
    rw [← h.2]
    unfold normE
    linear_combination Z y j 1 0*d + Cusp.conj (Z y j 2 0)*b
  have z := (plane_even hu m).1
  rw [r] at z
  exact absurd ((residues_iff 2 _).mpr (by simpa using z) : residues 2 (Cusp.s-2))
    (by unfold residues; decide)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
