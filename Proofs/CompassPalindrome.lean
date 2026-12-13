import Proofs.CompassMirror

/-! The conjugating path and its terminal color can be read back
from the reduced palindrome when the representation is faithful. -/
namespace Burau4.Compass
open ReflectionWords TurnCollection
noncomputable section

def palindrome (l : List Bool) :=
  (route (some true) l ++ [target l]) ++ (route (some true) l).reverse

theorem palindrome_red (l : List Bool) :
    (palindrome l).IsChain (· ≠ ·) := by
  have hh : (route (some true) l ++ [target l]).IsChain (· ≠ ·) := route_chain (some true) l
  have he : (target l :: (route (some true) l).reverse).IsChain (· ≠ ·) := by
    have hr := List.isChain_reverse.mpr (hh.imp (fun _ _ h => Ne.symm h))
    simpa using hr
  rw [palindrome,List.append_assoc]
  exact List.isChain_append.mpr
    ⟨(List.isChain_append.mp hh).1,he,(List.isChain_append.mp hh).2.2⟩

private theorem eval_reverse (l : List Color) : eval l.reverse = (eval l)⁻¹ := by
  induction l with
  | nil => simp [ReflectionWords.eval]
  | cons i l ih =>
    have e : (reflection i)⁻¹ = reflection i :=
      (mul_eq_one_iff_eq_inv'.mp (by rw [← pow_two,reflection_square])).symm
    rw [List.reverse_cons]
    simp [ReflectionWords.eval,e] at ih ⊢
    rw [ih]

theorem eval_palindrome (l : List Bool) : eval (palindrome l) = mirror l := by
  rw [mirror,transport,← eval_reverse,palindrome]
  simp [ReflectionWords.eval,mul_assoc]

theorem mirror_injective (hf : Faithful) : Function.Injective mirror := by
  intro l r e
  have he : spelling (palindrome l) = spelling (palindrome r) :=
    extended_injective hf (by
      change rep _ = rep _
      rw [rep_spelling,rep_spelling,eval_palindrome,eval_palindrome,e])
  have hp := spelling_injective (palindrome_red _) (palindrome_red _) he
  have hl := congrArg List.length hp
  simp [palindrome,route_length] at hl
  apply route_inj (i := some true)
  apply List.append_inj_left hp
  simp [route_length]; omega

end
end Burau4.Compass
