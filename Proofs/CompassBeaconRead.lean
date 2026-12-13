import Proofs.CompassBeaconBounds

/-! Two linear forms scale by fourth and inverse second powers in one frame. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {v : Vec}

def read (x : F2) (v : Vec) := line x ⬝ᵥ v
def rest (x y : F2) (v : Vec) := base*read y v-link y x*read x v
def act (x : F2) (k : ℤ) (v : Vec) := X (square x^k) *ᵥ v

theorem outer_value (x y : F2) (v : Vec) : read y (outer x *ᵥ v)=link y x*read x v := by
  rw [read,dotProduct_mulVec,outer,vecMul_vecMulVec]
  simp [read,link,dotProduct,Fin.sum_univ_three]
  ring

theorem read_next (x y : F2) (v : Vec) :
    read y (X (square x) *ᵥ v) = T (-2)*read y v+factor*(link y x*read x v) := by
  rw [split_square,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,← outer_value]
  simp only [read,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem read_step (x : F2) (v : Vec) :
    read x (X (square x) *ᵥ v)=T 4*read x v := by
  rw [read_next,self_link,← mul_assoc,← add_mul,scalar]

theorem rest_step (x y : F2) (v : Vec) :
    rest x y (X (square x) *ᵥ v)=T (-2)*rest x y v := by
  rw [rest,rest,read_next,read_step,← scalar]
  ring

theorem scale (x : F2) (l : Vec → R) (n : ℤ)
    (e : ∀ w, l (X (square x) *ᵥ w)=T n*l w) (k : ℤ) (v : Vec) :
    l (act x k v)=T (n*k)*l v := by
  unfold act
  induction k using Int.induction_on with
  | zero => rw [zpow_zero,X_one,one_mulVec,mul_zero,T_zero,one_mul]
  | succ k ih =>
    rw [add_comm,zpow_add,zpow_one,X_mul,← mulVec_mulVec,e,ih,mul_add,mul_one,T_add,mul_assoc]
  | pred k ih =>
    have t := e (X (square x^(-(k:ℤ)-1)) *ᵥ v)
    rw [mulVec_mulVec,← X_mul] at t
    rw [show square x*square x^(-(k:ℤ)-1)=square x^(-(k:ℤ)) by
      conv_lhs => lhs; rw [← zpow_one (square x)]
      rw [← zpow_add,show 1+(-(k:ℤ)-1)= -(k:ℤ) by omega]] at t
    rw [ih] at t
    apply mul_left_cancel₀ (peak_T n).ne
    rw [← t,← mul_assoc,← T_add,show n+n*(-(k:ℤ)-1)=n*(-(k:ℤ)) by ring]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
