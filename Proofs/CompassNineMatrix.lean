import Proofs.CompassNineDual

/-! Values and first derivatives of all matrix entries over
the quadratic ring. The seed vector here is held constant. -/
namespace Burau4.Compass.Nine
open Polynomial
noncomputable section

def valueM (w : List Bool) : KM := (pencil w).map ev
def derivM (w : List Bool) : KM := (pencil w).map jet

theorem mult_mul (A B : KM) (v : V) :
    mult (A*B) v = mult A (mult B v) := by
  have he : entry (mult B v) = B.mulVec (entry v) := by
    funext j
    fin_cases j <;> rfl
  rw [mult,mult,he,Matrix.mulVec_mulVec]

theorem mult_add (A B : KM) (v : V) :
    mult (A+B) v = mult A v + mult B v := by
  simp [mult,Matrix.add_mulVec]

theorem mult_one (v : V) : mult 1 v = v := by simp [mult,entry]

theorem mult_smul (x : K) (A : KM) (v : V) :
    mult (x • A) v = scale x (mult A v) := by
  simp [mult,scale,Matrix.smul_mulVec]

theorem value_cons (d : Bool) (w : List Bool) (v : V) :
    mult (valueM (d::w)) v = act d (mult (valueM w) v) := by
  have hh : valueM (d::w) = (step X d).map ev * valueM w := by
    apply Matrix.ext; intro i j
    simp [valueM,pencil_cons,Matrix.mul_apply]
  rw [hh,mult_mul]
  generalize mult (valueM w) v = u
  cases d <;> simp [mult,Matrix.mulVec,dotProduct,Fin.sum_univ_three,entry,step,act,ev_X] <;> ring

theorem jet_matrix (A B : PM) :
    (A*B).map jet = A.map ev * B.map jet + A.map jet * B.map ev := by
  have he (f g : ℤ[X]) : jet (f+g) = jet f + jet g := by simp [jet,mul_add]
  apply Matrix.ext; intro i j
  simp [Matrix.mul_apply,Fin.sum_univ_three,he,jet_mul]
  ring

theorem deriv_cons (d : Bool) (w : List Bool) (v : V) :
    mult (derivM (d::w)) v = act d (mult (derivM w) v) + changeCol d (mult (valueM w) v) := by
  have hh : derivM (d::w) = (step X d).map ev * derivM w + (step X d).map jet * valueM w := by
    rw [derivM,pencil_cons,jet_matrix]; rfl
  rw [hh,mult_add,mult_mul,mult_mul]
  generalize mult (derivM w) v = u
  generalize mult (valueM w) v = s
  cases d <;> simp [mult,Matrix.mulVec,dotProduct,Fin.sum_univ_three,entry,step,act,changeCol,jet,ev_X] <;>
    ring

theorem value_nil : valueM [] = 1 := by
  apply Matrix.ext; intro i j
  by_cases hh : i = j <;> simp [valueM,pencil,Matrix.one_apply,hh]

theorem deriv_nil : derivM [] = 0 := by
  apply Matrix.ext; intro i j
  by_cases hh : i = j <;> simp [derivM,pencil,hh,jet]

end
end Burau4.Compass.Nine
