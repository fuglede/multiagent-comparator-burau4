import Proofs.CompassMatchLong

/-! Along the common growth direction the phase exponent is affine. The sign is constant. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

def toll (g : Bool) (n : ℕ) := n + cost g false n

theorem moment_run (l r : List Bool) (d : Bool) (m : ℕ) :
    moment (l ++ (run d m ++ r)) = moment (l++r) + (if d then 0 else 6*m : ℤ) := by
  cases d
  · simpa [crossWord,extra,run] using cross_moment l r 0 m
  · simpa [run,extra] using moment_insert l r m

namespace Frame

variable (f : Frame) (a b c i : ℕ)

theorem moment_word :
    moment (f.word a b c) = moment (f.u ++ f.v ++ f.w ++ f.z) +
      (if f.g then 6*a + 6*c else 6*b : ℤ) := by
  rw [word,rear,moment_run,← List.append_assoc,moment_run,front,
    List.append_assoc f.u,List.append_assoc f.u,List.append_assoc (run _ _),
    List.append_assoc (run _ _),moment_run]
  cases f.g <;> simp [List.append_assoc]; omega

theorem moment_growth :
    moment (f.word (a+i) (b+i) (c+i)) =
      moment (f.word a b c) + (toll f.g (6*i) : ℤ) := by
  rw [moment_word,moment_word]
  cases f.g <;> simp [toll,cost] <;> omega

theorem sign_growth :
    sign (f.word (a+i) (b+i) (c+i)).length = sign (f.word a b c).length := by
  have he : (f.word (a+i) (b+i) (c+i)).length = (f.word a b c).length + 2*(9*i) := by
    simp [word,front,rear,run]; omega
  rw [he,sign,sign,pow_add,pow_mul]
  simp

end Frame

end
end Burau4.Compass.Match
