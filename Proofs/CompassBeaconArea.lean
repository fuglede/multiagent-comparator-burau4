import Proofs.CompassBeaconCoordinates

/-! A nonzero signed area separates the third pole from the span of the first two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open Middle
variable {x y z : F2}

def area (x y z : F2) :=
  (horizontal y-horizontal x)*(vertical z-vertical x) -
    (horizontal z-horizontal x)*(vertical y-vertical x)

def side (u v : Vec) := u 0*transv v-transv u*v 0

def cut (x y : F2) : Vec →ₗ[R] R where
  toFun v := side (point (x⁻¹*y)) (X x⁻¹ *ᵥ v)
  map_add' v w := by simp [mulVec_add,side,transv]; ring
  map_smul' k v := by simp [mulVec_smul,side,transv]; ring

theorem cut_point (x y z : F2) :
    cut x y (point z)=side (point (x⁻¹*y)) (point (x⁻¹*z)) := by
  rw [point_mul x⁻¹ z]; rfl

theorem cut_left (x y : F2) : cut x y (point x)=0 := by
  rw [cut_point,inv_mul_cancel,point_one]
  simp [side,transv,pole]

theorem cut_right (x y : F2) : cut x y (point y)=0 := by
  rw [cut_point,side,mul_comm,sub_self]

theorem side_slope (y z : F2) :
    mom 1 (side (point y) (point z))=4*(horizontal y*vertical z-horizontal z*vertical y) := by
  unfold side
  rw [map_sub,(moments_mul _ _).2,(moments_mul _ _).2,value_transv,value_transv,
    (value_point y).1,(value_point z).1]
  change _+_ * altitude z-(altitude y*_+_)=_
  rw [altitude_eq,altitude_eq]
  ring

theorem cut_slope (x y z : F2) : mom 1 (cut x y (point z))=4*area x y z := by
  rw [cut_point,side_slope,area]
  simp only [horizontal,vertical,map_mul,index_mul,map_inv,
    show ∀ u, Middle.indexB u⁻¹ = -Middle.indexB u by intro u; simp [Middle.indexB]]
  ring

theorem cut_ne (h : area x y z≠0) : cut x y (point z)≠0 := by
  intro t
  have a := cut_slope x y z
  rw [t,map_zero] at a
  omega

theorem area_sep (h : area x y z≠0) : X (square x)≠X (square y) := by
  intro e
  apply h
  simp [area,horizontal,vertical,equal_index e,equal_other e]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
