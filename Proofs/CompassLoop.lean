import Proofs.CompassConjugation

/-! Extend a path by its retracing and a triangle. This gives
a closed word of odd length with a prescribed symmetry. -/
namespace Burau4.Compass
open ReflectionWords TurnCollection
noncomputable section

def loop (l : List Bool) := l ++ back l ++ [true,true,true]

theorem route_append (i : Color) (l r : List Bool) :
    route i (l++r) = route i l ++ route (finish i l) r := by
  induction l generalizing i <;> simp [route,finish, *]

theorem retrace (i : Color) (l : List Bool) :
    finish i (l ++ back l) = i ∧
    route i (l ++ back l) ++ [i] =
      (route i l ++ [finish i l]) ++ (route i l).reverse := by
  induction l generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons d l ih =>
    have hn : next (next i d) (!d) = i := by rcases i with _|(_|_) <;> cases d <;> rfl
    obtain ⟨hf,hr⟩ := ih (next i d)
    rw [show back (d::l) = back l ++ [!d] by simp [back],List.cons_append,
        ← List.append_assoc,finish,finish_append,hf,finish,hn,finish,
        route,route_append,hf,route,route,route]
    simp [hr,finish]

theorem loop_route (l : List Bool) :
    route (some true) (loop l) = palindrome l ++ [some false,none] := by
  obtain ⟨hf,hr⟩ := retrace (some true) l
  rw [loop,route_append,hf]
  change route (some true) (l ++ back l) ++ ([some true] ++ [some false,none]) = _
  rw [← List.append_assoc,hr]
  rfl

theorem loop_closed (l : List Bool) : Closed (loop l) :=
  (closed_iff (some true) _).mpr (by rw [loop,finish_append,(retrace _ _).1]; rfl)

theorem loop_length (l : List Bool) : (loop l).length = l.length*2 + 3 := by
  simp [loop,back]; omega

theorem loop_square_iff (l : List Bool) :
    Square (loop l) ↔ pencil l 0 0 = 0 := by
  have he : ReflectionWords.eval (route (some true) (loop l)) = mirror l * pair := by
    rw [loop_route,← eval_palindrome]
    simp [ReflectionWords.eval,pair]
  have hi : (mirror l)⁻¹ = mirror l :=
    (mul_eq_one_iff_eq_inv'.mp (by
      apply Units.ext
      rw [Units.val_mul,← pow_two,mirror_sq,Units.val_one])).symm
  have hs : pencil (loop l)^2 = scalar (high (loop l)*2) ↔ mirror l * pair = pair⁻¹ * mirror l := by
    rw [← power_iff (some true) (loop_closed l),he,pow_two,mul_eq_one_iff_eq_inv,
      mul_inv_rev,hi]
  exact ⟨fun h => corner_of_conjugate (hs.mp h.eq),
    fun h => ⟨loop_closed l,by rw [loop_length]; omega,hs.mpr (conjugate_pair h)⟩⟩

end
end Burau4.Compass
