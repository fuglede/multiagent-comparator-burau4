import Proofs.CompassSignalFrame

/-! The first two Laurent moments form a first-order product rule. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix

private theorem scale (a n : ℤ) :
    LaurentPolynomial.C a * T n = a • (T n : R) := by simp [zsmul_eq_mul]

theorem moments_mul (x y : R) :
    mom 0 (x*y) = mom 0 x * mom 0 y ∧
    mom 1 (x*y) = mom 1 x * mom 0 y + mom 0 x * mom 1 y := by
  induction x using LaurentPolynomial.induction_on' with
  | add x z h k =>
    rw [add_mul,map_add,map_add,map_add,map_add,h.1,k.1,h.2,k.2]
    constructor <;> ring
  | C_mul_T n a =>
    induction y using LaurentPolynomial.induction_on' with
    | add x z h k =>
      rw [mul_add,map_add,map_add,map_add,map_add,h.1,k.1,h.2,k.2]
      constructor <;> ring
    | C_mul_T m b =>
      simp only [scale,smul_mul_assoc,mul_smul_comm,← T_add,map_zsmul,mom_t]
      simp only [zsmul_eq_mul]
      constructor <;> ring

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
def value (X : M) : Mat := X.map (mom 0)
def slope (X : M) : Mat := X.map (mom 1)

theorem value_mul (X Y : M) : value (X*Y) = value X * value Y := by
  apply Matrix.ext; intro i j
  simp [value,Matrix.mul_apply,Fin.sum_univ_three,map_add,(moments_mul _ _).1]

theorem slope_mul (X Y : M) :
    slope (X*Y) = slope X * value Y + value X * slope Y := by
  apply Matrix.ext; intro i j
  simp [value,slope,Matrix.mul_apply,Fin.sum_univ_three,map_add,(moments_mul _ _).2]
  ring

theorem m_zero : mom 0 1 = 1 := by simpa using mom_t 0 0
theorem m_one : mom 1 1 = 0 := by simpa using mom_t 1 0

theorem value_one : value 1 = 1 := by
  apply Matrix.ext; intro i j
  simp [value,Matrix.one_apply,apply_ite (mom 0),m_zero]

theorem slope_one : slope 1 = 0 := by
  apply Matrix.ext; intro i j
  simp [slope,Matrix.one_apply,apply_ite (mom 1),m_one]

def step : Mat := !![0,1,0; -3,0,-8; 1,0,3]
def undoStep : Mat := !![0,-3,-8; 1,0,0; 0,1,3]
def diff : Mat := !![0,0,0; 0,0,-8; -1,0,0]

theorem step_left : undoStep * step = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem step_right : step * undoStep = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem value_forward (i : ℤ) : value (forward i) = step := by
  have hp : mom 0 P = 3 := by simpa using m0p1 0
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [value,forward,step,m_zero,hp,mom_t,j_mom,m0p2]

theorem slope_forward (i : ℤ) : slope (forward i) = i • diff := by
  have hp : mom 1 P = 0 := by simpa using m1p1 0
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [slope,forward,diff,m_one,hp,mom_t,j_mom,m1p2]; ring

end
end Burau4.Compass.Signal
