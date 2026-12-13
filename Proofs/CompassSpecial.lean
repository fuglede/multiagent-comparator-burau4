import Proofs.CompassPlane

/-! At t = 1 the three reflections commute. A mirror fixing the
third row must specialize to one of the two interchanges. -/
namespace Burau4.Compass
open LaurentPolynomial ReflectionWords NormalizedReflectionFrame
noncomputable section

def oneMap : R →+* ℤ := eval₂ (RingHom.id ℤ) 1
def atOne : M →+* ZM := oneMap.mapMatrix

def special : Color → ZM
  | none => !![0,1,0;1,0,0;0,0,1]
  | some true => !![1,0,0;0,1,0;0,0,-1]
  | some false => !![0,-1,0;-1,0,0;0,0,1]

theorem atOne_reflection (i : Color) : atOne (reflection i).val = special i := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  change (reflection i).val.map oneMap = _
  apply Matrix.ext
  intro j k
  rcases i with _|(_|_) <;> fin_cases j <;> fin_cases k <;>
    norm_num [hs,special,reflection_T,reflection_U,oneMap,z,u,t,eval₂_T]

theorem atOne_mirror (l : List Bool) : atOne (mirror l).val = special (target l) := by
  have hc (i j : Color) : special i * special j = special j * special i := by
    rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> decide
  have he (v : List Color) : atOne (eval v).val * special (target l) =
      special (target l) * atOne (eval v).val := by
    induction v with
    | nil => simp [ReflectionWords.eval]
    | cons c v ih =>
      rw [show eval (c::v) = reflection c * eval v from rfl,Units.val_mul,map_mul,
        atOne_reflection,mul_assoc,ih,← mul_assoc,hc c,mul_assoc]
  rw [mirror,transport,Units.val_mul,Units.val_mul,map_mul,map_mul,atOne_reflection,
    he,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]

theorem target_ne {l : List Bool} (h : pencil l 0 0 = 0) : target l ≠ some true := by
  intro ht
  have he := congrArg (fun Z : ZM => Z 2 2) (atOne_mirror l)
  change oneMap ((mirror l).val 2 2) = special (target l) 2 2 at he
  rw [plane_row h,ht] at he
  norm_num [special] at he

theorem plane_swap {l : List Bool} (h : pencil l 0 0 = 0) :
    (mirror l).val 0 0 = 0 ∧ (mirror l).val 1 1 = 0 := by
  refine (plane_cases h).resolve_left ?_
  intro hd
  have he := congrArg (fun Z : ZM => Z 1 0) (atOne_mirror l)
  change oneMap ((mirror l).val 1 0) = special (target l) 1 0 at he
  have hn := target_ne h
  rw [hd.1,map_zero] at he
  generalize target l = i at hn he
  rcases i with _|(_|_) <;> contradiction

end
end Burau4.Compass
