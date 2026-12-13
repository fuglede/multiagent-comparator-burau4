import Proofs.CompassPivotRoutes

/-! The simultaneous centralizer of the two rank-one operators has only one nonscalar direction. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


variable {A : PM}

theorem extract :
    (X : ℤ[X]) • (projector - projector*qLine) + qLine * (projector - projector*qLine) =
    ((X+X^3)*(1-X) : ℤ[X]) • (pick : PM) := by
  simp [projector,qLine,jump,pick]
  (repeat' apply And.intro) <;> ring

theorem pick_commutes (hp : Commute projector A) (hq : Commute qLine A) :
    Commute (pick : PM) A := by
  have he := hp.sub_left (hp.mul_left hq)
  have hc := ((he.smul_left (X : ℤ[X])).add_left (hq.mul_left he)).eq
  rw [extract,smul_mul_assoc,mul_smul_comm] at hc
  have hn : ((X+X^3)*(1-X) : ℤ[X]) ≠ 0 := by
    intro hz
    have := congrArg (eval (2 : ℤ)) hz
    norm_num at this
  exact smul_right_injective PM hn hc

def shear (x y : ℤ[X]) : PM :=
  !![x,0,0; 0,x-X*y,-X*y; 0,y,x+y]

theorem centralizer (hp : Commute projector A) (hq : Commute qLine A) :
    A = shear (A 0 0) (A 2 1) := by
  have hk := (pick_commutes hp hq).eq
  have h (i j : Fin 3) : ((pick : PM) * A) i j = (A * (pick : PM)) i j := congrArg (fun M => M i j) hk
  have g (i j : Fin 3) : (projector * A) i j = (A * projector) i j := congrArg (fun M => M i j) hp.eq
  have h01 := h 0 1
  have h02 := h 0 2
  have h10 := h 1 0
  have h20 := h 2 0
  simp [pick,Matrix.mul_apply,Fin.sum_univ_three] at h01 h02 h10 h20
  have g01 := g 0 1
  have g02 := g 0 2
  have g20 := g 2 0
  simp [projector,Matrix.mul_apply,Fin.sum_univ_three,h01,h02,← h10,← h20] at g01 g02 g20
  have h22 : A 2 2 = A 0 0 + A 2 1 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
    linear_combination -g20
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [shear,h01,h02,← h10,← h20,h22]
  · linear_combination g01
  · linear_combination g02 - X * h22

end
end Burau4.Compass.Pivot
