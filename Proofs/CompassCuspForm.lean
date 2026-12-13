import Proofs.CompassCuspRing

/-! The invariant form and the two primitive isotropic columns. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

def col (d : Bool) : V := if d then ![1,-s,s] else ![s,1,-1]

def row (d : Bool) : V := if d then ![1,1,s] else ![s,1,s]

def gram : M :=
  !![2*s,1+s,s*(1+s); s*(1+s),2*s,s*(1+s); 1+s,1+s,2*s]

def dual (v : V) : V := (conj ∘ v) ᵥ* gram

def nilp (v : V) := vecMulVec v (dual v)

def invStep (d : Bool) : M :=
  if d then !![0,1-s,0; 0,0,1; s-1,-(2-s)*(1-s),s-2]
  else !![0,0,1; -1,s-2,-1-s; 0,1-s,0]

theorem dual_col (d : Bool) : dual (col d) = row d := by
  funext i; cases d <;> fin_cases i <;> decide +kernel

theorem col_zero (d : Bool) : dual (col d) ⬝ᵥ col d = 0 := by
  cases d <;> decide +kernel

theorem inverse (d : Bool) : step s d * invStep d = 1 ∧ invStep d * step s d = 1 := by
  cases d <;> decide +kernel

theorem isometry (d : Bool) :
    ((step s d).map conj)ᵀ * gram * step s d = gram := by
  cases d <;> decide +kernel

theorem dual_step (v : V) (d : Bool) :
    dual (step s d *ᵥ v) ᵥ* step s d = dual v := by
  have he : conj ∘ (step s d *ᵥ v) = (conj ∘ v) ᵥ* ((step s d).map conj)ᵀ := by
    rw [vecMul_transpose]
    funext j
    exact conj.map_mulVec _ _ _
  rw [dual,he,vecMul_vecMul,vecMul_vecMul,← mul_assoc,isometry]
  rfl

theorem dual_pull (v : V) (d : Bool) :
    dual (step s d *ᵥ v) = dual v ᵥ* invStep d := by
  conv_rhs => rw [← dual_step v d,vecMul_vecMul,(inverse d).1,vecMul_one]

theorem nilp_step (v : V) (d : Bool) :
    nilp (step s d *ᵥ v) = step s d * nilp v * invStep d := by
  rw [nilp,dual_pull,nilp,mul_vecMulVec,vecMulVec_mul]

theorem nilp_scale (v : V) {a b : E} (h : a*b = 1) : nilp (a • v) = nilp v := by
  have he : conj ∘ (a • v) = conj a • (conj ∘ v) := by
    funext j; simp
  rw [nilp,dual,he,smul_vecMul,smul_vecMulVec,vecMulVec_smul,← mul_smul,unit_scalar h,one_smul]
  rfl

end
end Burau4.Compass.Cusp
