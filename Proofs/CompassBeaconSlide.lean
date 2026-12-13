import Proofs.CompassBeaconArea

/-! Normalize each power to fix its reflecting plane pointwise. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y g h : F2} {k l : ℤ}

def move (g : F2) (k : ℤ) (v : Vec) : Vec := (T (2*k):R) • (X g *ᵥ v)

theorem move_mul (g h : F2) (k l : ℤ) (v : Vec) :
    move (g*h) (k+l) v=move g k (move h l v) := by
  rw [move,move,move,X_mul,← mulVec_mulVec,mulVec_smul,smul_smul,mul_add,T_add]

theorem move_zero (g : F2) (v : Vec) : move g 0 v=X g *ᵥ v := by
  rw [move,mul_zero,T_zero,one_smul]

theorem move_one (v : Vec) : move 1 0 v=v := by rw [move_zero,X_one,one_mulVec]

theorem move_point (g x : F2) (k : ℤ) : move g k (point x)= (T (2*k):R) • point (g*x) := by
  rw [point_mul,move]

theorem outer_vector (x : F2) (v : Vec) : outer x *ᵥ v=read x v • point x := by
  funext i
  simp [outer,vecMulVec,mulVec,dotProduct,read,Fin.sum_univ_three]
  ring

def residual (x : F2) (i : Fin 3) (v : Vec) := base*v i-read x v*point x i

theorem residual_step (x : F2) (i : Fin 3) (v : Vec) :
    residual x i (X (square x) *ᵥ v)=T (-2)*residual x i v := by
  rw [residual,residual,read_step,split_square,add_mulVec,smul_mulVec,one_mulVec,
    smul_mulVec,outer_vector,← scalar]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem slide_power (x : F2) (k : ℤ) (v : Vec) :
    base • (move (square x^k) k v-v)=((T (6*k)-1)*read x v) • point x := by
  funext i
  have t := scale x _ (-2) (residual_step x i) k v
  rw [residual,residual,scale x _ 4 (read_step x)] at t
  change base*(T (2*k)*act x k v i-v i)=(T (6*k)-1)*read x v*point x i
  have u := congrArg (fun w : R => T (2*k)*w) t
  simp only [mul_sub,← mul_assoc,← T_add,show 2*k+ -2*k=0 by omega,T_zero,
    one_mul,show 2*k+4*k=6*k by omega] at u
  linear_combination u

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
