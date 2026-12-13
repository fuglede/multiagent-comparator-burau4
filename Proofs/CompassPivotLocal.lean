import Proofs.CompassMatchCriteria

/-! A change of basis at the two ends of an edge. Both seed lines and the corner coordinate are preserved. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


def gauge (a : Bool) : PM :=
  if a then !![X,0,0; 0,0,-X; 0,1,1+X] else !![1,0,0;0,1+X,X;0,-1,0]

def axisCost (a : Bool) : ℤ[X] := if a then X else 1

theorem gauge_mul (a : Bool) : gauge a * gauge (!a) = (X : ℤ[X]) • (1 : PM) := by
  apply Matrix.ext; intro i j
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp [gauge,Matrix.mul_apply,Fin.sum_univ_three] ; ring

theorem direct_p :
    (X : ℤ[X]) • (step X true * gauge false) = -(gauge true * (step X true ^ 2)) := by
  simp [step,gauge,pow_two]
  (repeat' apply And.intro) <;> ring

theorem direct_q :
    step X false * gauge true = -(gauge false * (step X false ^ 2)) := by
  simp [step,gauge,pow_two]
  (repeat' apply And.intro) <;> ring

theorem bend (a : Bool) :
    step X (!a) * step X a * gauge a = gauge a * (step X a * step X (!a)) := by
  cases a <;> simp [step,gauge] <;> (repeat' apply And.intro) <;> ring

end
end Burau4.Compass.Pivot
