import Proofs.CompassMatchExtent

/-! The exceptional line coefficients of the quadratic are exactly the projections of the outer plane components. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


namespace Frame

variable (f : Frame)

def outerR := part f.g true * f.right false
def outerL (k : ℕ) := sign k • (part f.g true * f.left false)
def edges (n m a b c k j : ℕ) := if f.g then
    lift k (lift (m+a) (f.outerL j)) = -lift (n+cost f.g true b) f.outerR
  else lift k (lift (n+cost f.g true b+c) f.outerR) = -lift m (f.outerL j)

variable {f} {a b c i n m j k : ℕ}

theorem edge_eq (hi : 0 < i)
    (h : f.motion a b c m true 1) (k : f.motion a b c m true (X^(6*i))) :
    f.edges (f.distance a) m (6*a) (6*b) (6*c) (6*i) (f.word a b c).length := by
  have ht : (X^(6*i) : ℤ[X]) ≠ 1 := by simpa using (powers hi).symm
  unfold motion at h k
  have he := two_axis ht h k
  unfold edges outerR outerL
  cases hg : f.g <;> simp only [hg,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] at he ⊢ <;> exact he

theorem edge_silent (h : f.outerR = 0 ∧ f.outerL j = 0) : f.silent :=
  ⟨h.1,(smul_eq_zero.mp h.2).resolve_left (sign_ne _)⟩

theorem edge_live (he : f.edges n m a b c k j) (hs : ¬ f.silent) : f.live := by
  by_contra ht
  have hz : f.outerR = 0 := dead_line ht
  apply hs
  apply edge_silent (j := j)
  refine ⟨hz,?_⟩
  unfold edges at he
  split at he
  · rw [hz,lift_zero,neg_zero] at he
    exact by_contra fun hn => lift_ne _ (lift_ne _ hn) he
  · rw [hz,lift_zero,lift_zero,eq_neg_iff_add_eq_zero,zero_add] at he
    exact by_contra fun hn => lift_ne _ hn he

end Frame

end
end Burau4.Compass.Match
