import Proofs.CompassFree

/-! The first column records the negative axis of a reflection.
Proportional columns give the same reflection by anisotropy. -/
namespace Burau4.Compass
open LaurentPolynomial ReflectionWords NormalizedReflectionFrame
noncomputable section

def pick {K : Type*} [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  !![1,0,0; 0,0,0; 0,0,0]

def axisM (i : Color) : M := frame i * pick

def dual (i : Color) : M := match i with
  | none => !![1,-1,0;0,0,0;0,0,0]
  | some true => !![0,-1-u,(-z-u)*u;0,0,0;0,0,0]
  | some false => !![1,-u,0;0,0,0;0,0,0]

theorem axisM_outer (i : Color) : 1 - (reflection i).val = axisM i * dual i := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  rcases i with _|(_|_) <;>
    simp [hs,reflection_U,reflection_T,axisM,pick,frame,dual,Matrix.one_fin_three,zu] <;>
    (repeat' apply And.intro)
  all_goals first | (funext k; fin_cases k; rfl) | linear_combination -uz | linear_combination uz |
    linear_combination -(z+u)*uz | linear_combination (z+u)*uz

theorem axisM_neg (i : Color) : (1 + (reflection i).val) * axisM i = 0 := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  rcases i with _|(_|_) <;>
    simp [hs,reflection_U,reflection_T,axisM,pick,frame,Matrix.one_fin_three,uz] <;>
    apply Matrix.ext <;> intro k j <;> fin_cases k <;> fin_cases j <;> simp <;>
    first | linear_combination uz | linear_combination -uz | linear_combination -(z+u)*uz

end
end Burau4.Compass
