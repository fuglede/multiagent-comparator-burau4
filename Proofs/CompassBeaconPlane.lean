import Proofs.CompassMiddleWitness

/-! The peripheral matrix is a scalar plus a rank-one map, without division. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

abbrev Vec := Fin 3 → R

def pole : Vec := ![0,Sides.S,1]
def normal : Vec := ![0,1,1]
def base : R := 1+Sides.S
def factor : R := (1+T 1)*(T (-1)-T 2)
def square (x : F2) := x*loop*x⁻¹
def point (x : F2) := X x *ᵥ pole
def line (x : F2) := normal ᵥ* X x⁻¹
def link (x y : F2) := line x ⬝ᵥ point y
def outer (x : F2) := vecMulVec (point x) (line x)

theorem base_ends : TurnDegrees.Ends base 1 1 := by
  have t : TurnDegrees.Ends Sides.S 1 1 :=
    (ends_T 1).neg.add (ends_T (-1)).neg (by decide) (by decide)
  exact ends_one.add t (by decide) (by decide)

theorem split_loop : X loop = (T (-2):R) • (1:M) + factor • vecMulVec pole normal := by
  rw [loop_matrix]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [invol,diagonalStep,refl,Matrix.mul_apply,Fin.sum_univ_three,
      pole,normal,factor,P,Sides.S,B,C',-T_mul]
  all_goals
    simp only [sub_eq_add_neg,add_mul,mul_add,neg_mul,mul_neg,← T_add,
      mul_one,one_mul]
    norm_num
  all_goals ring

theorem scalar : T (-2)+factor*base=T 4 := by
  simp only [factor,base,Sides.S,sub_eq_add_neg,add_mul,mul_add,
    neg_mul,mul_neg,← T_add,mul_one,one_mul]
  norm_num
  ring

theorem split_square (x : F2) :
    X (square x)=(T (-2):R) • (1:M)+factor • outer x := by
  rw [square,X_mul,X_mul,split_loop,mul_add,add_mul,mul_smul_comm,mul_one,
    smul_mul_assoc,← X_mul,mul_inv_cancel,X_one,mul_smul_comm,smul_mul_assoc,
    mul_vecMulVec,vecMulVec_mul]
  rfl

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
