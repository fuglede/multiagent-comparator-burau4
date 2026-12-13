import Proofs.CompassPoleRigid

/-! The transverse block of a vertex element with even line exponent has determinant one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open scoped Cusp

structure PlaneData (u : F2) (m : ℤ) : Prop where
  corner : Z u m 0 0 = 1
  top : Z u m 0 1 = 0 ∧ Z u m 0 2 = 0
  side : Z u m 1 0 = 0 ∧ Z u m 2 0 = 0

theorem plane_data {u : F2} {m : ℤ} (h : u ∈ H) (e : X u 0 0 = T (-m)) :
    PlaneData u m := by
  have v := vertex_of_mem h
  constructor
  · rw [Z_entry,e,mult,← map_mul,← T_add,add_neg_cancel,T_zero,map_one]
  · simp [Z_entry,v.top.1,v.top.2]
  · simp [Z_entry,v.side.1,v.side.2]

theorem det_plane {u : F2} {m : ℤ} (h : u ∈ H) (e : X u 0 0 = T (-m))
    (he : m%2 = 0) :
    Z u m 1 1 * Z u m 2 2 - Z u m 1 2 * Z u m 2 1 = 1 := by
  have a := congrArg atSix (plane_det (vertex_of_mem h) e)
  rw [map_sub,map_mul,map_mul] at a
  have b : mult m * mult m * mult m = 1 := by
    rw [← mult_add,← mult_add,show m+m+m=6*(m/2) by omega,mult,atSix,eval₂_T,zpow_mul,
      show ζ^(6:ℤ)=1 by decide,one_zpow,Units.val_one]
  simp only [Z_entry]
  change _ = mult m at a
  linear_combination mult m * mult m * a + b

theorem plane_star {u : F2} {m : ℤ} (h : u ∈ H) (e : X u 0 0 = T (-m))
    (he : m%2 = 0) :
    Cusp.conj (Z u m 2 2) = Z u m 1 1 ∧ Cusp.conj (Z u m 2 1) = Z u m 1 2 := by
  have v := plane_data h e
  have t := det_plane h e he
  have a := congrArg (fun M : Cusp.M => M 1 1) (Z_cancel u m)
  have b := congrArg (fun M : Cusp.M => M 1 2) (Z_cancel u m)
  have c := congrArg (fun M : Cusp.M => M 2 2) (Z_cancel u m)
  have d := congrArg (fun M : Cusp.M => M 2 1) (Z_cancel u m)
  have h₁ := adjoint u m 1 2
  have h₂ := adjoint u m 2 2
  simp [coeff] at h₁ h₂
  simp [Matrix.mul_apply,Fin.sum_univ_three,v.top.1,v.top.2,h₁,h₂] at a b c d
  constructor
  · linear_combination Z u m 1 1*c - Z u m 1 2*d - Cusp.conj (Z u m 2 2)*t
  · linear_combination Z u m 1 2*a - Z u m 1 1*b - Cusp.conj (Z u m 2 1)*t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
