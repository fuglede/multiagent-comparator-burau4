import Proofs.CompassBeaconRigidity

/-! The transverse derivative of a transported pole records both signed exponent sums. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open Middle
variable {x y z : F2}

def horizontal (x : F2) := Middle.indexB (exchange x)
def vertical (x : F2) := Middle.indexB x
def transv (v : Vec) := v 0+v 1-Sides.S*v 2

theorem point_mul (x y : F2) : point (x*y)=X x *ᵥ point y := by
  rw [point,point,X_mul,← mulVec_mulVec]

theorem point_one : point 1=pole := by rw [point,X_one,one_mulVec]

theorem value_point (x : F2) :
    mom 0 (point x 0)=2*vertical x ∧
    mom 0 (point x 1)=2*vertical x-2 ∧
    mom 0 (point x 2)=1-2*vertical x := by
  have e (i k : Fin 3) : mom 0 (X x i k) = powerB (vertical x) i k :=
    congrArg (fun A : Mat => A i k) (value_index x)
  simp only [point,pole,mulVec,dotProduct,Fin.sum_univ_three,map_add,
    (moments_mul _ _).1,e,Sides.S,crossing_matrix]
  norm_num [mom_t,m_zero]
  constructor
  · ring
  exact ⟨by ring,by ring⟩

theorem value_transv (x : F2) : mom 0 (transv (point x))=0 := by
  obtain ⟨h,i,j⟩ := value_point x
  norm_num [transv,(moments_mul _ _).1,Sides.S,mom_t,h,i,j]
  ring

def altitude (x : F2) := mom 1 (transv (point x))

theorem altitude_axis (x : F2) : altitude (axisGen*x)=altitude x-2 := by
  have h := (value_point x).1
  have u := (value_point x).2.1
  have t : X axisGen=diagonalStep 1 := by simpa using axis_matrix 1
  norm_num [altitude,point_mul,t,transv,diagonalStep,mulVec_diagonal,
    (moments_mul _ _).2,mom_t,h,u]
  ring



theorem altitude_cross (x : F2) : altitude (crossGen*x)=altitude x-2 := by
  obtain ⟨_,u,v⟩ := value_point x
  rw [altitude,point_mul,cross_X.1,← mulVec_mulVec]
  norm_num [altitude,transv,exch,refl,mulVec,dotProduct,Fin.sum_univ_three,
    (moments_mul _ _).1,(moments_mul _ _).2,P,B,C',Sides.S,mom_t,m_zero,m_one,u,v]
  ring

theorem altitude_translate (x y : F2) :
    altitude (x*y)=altitude y-2*(horizontal x+vertical x) := by
  induction x using FreeGroup.induction_on generalizing y with
  | one => simp [horizontal,vertical,Middle.indexB]
  | of d =>
    cases d
    · change altitude (axisGen*y)=_
      rw [altitude_axis]
      change _=altitude y-2*(horizontal axisGen+vertical axisGen)
      rw [horizontal,exchange_a]; simp [vertical,Middle.indexB,countB,axisGen,crossGen]
    change altitude (crossGen*y)=altitude y-2*(horizontal crossGen+vertical crossGen)
    rw [altitude_cross]
    rw [horizontal,exchange_b]; simp [vertical,Middle.indexB,countB,axisGen,crossGen]
  | inv_of d ih =>
    have t := ih ((FreeGroup.of d)⁻¹*y)
    rw [mul_inv_cancel_left] at t
    simp only [horizontal,vertical,map_inv,Middle.indexB,toAdd_inv] at t ⊢
    omega
  | mul x z a b =>
    rw [mul_assoc,a,b]
    simp only [horizontal,vertical,map_mul,index_mul]
    omega

theorem altitude_eq (x : F2) : altitude x= -2*(horizontal x+vertical x) := by
  have t := altitude_translate x 1
  rw [mul_one,show altitude 1=0 by simp [altitude,point_one,transv,pole]] at t
  omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
