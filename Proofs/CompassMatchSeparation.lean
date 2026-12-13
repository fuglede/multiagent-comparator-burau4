import Proofs.CompassMatchRigidity

/-! Large gaps force the two norm identities and annihilate the outer plane contributions to the middle line. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

variable {A B C D : PM} {r s n m a b c : ℕ}

theorem isolated (ha : cap r A) (hb : cap r B) (hc : cap s C) (hd : cap s D)
    (la : r < c) (lc : s < a)
    (hl : m+s < n) (hh : m+a+s < n+c)
    (he : packet n c A B = packet m a C D) : B = 0 ∧ C = 0 := by
  constructor
  · by_contra ht
    have := (hb.shift (n+c)).hit (ha.shift n) (hc.shift m) (hd.shift (m+a))
      ((add_comm _ _).trans he) (lift_ne _ ht) (by omega)
    omega
  · by_contra ht
    have := (hc.shift m).hit (hd.shift (m+a)) (ha.shift n) (hb.shift (n+c))
      he.symm (lift_ne _ ht) (by omega)
    omega

def sign (k : ℕ) := Polynomial.C ((-1 : ℤ)^k)
theorem sign_rating (k : ℕ) : rating (sign k) = 1 := by
  induction k with
  | zero => simp [sign,rating_one]
  | succ k ih =>
    rw [sign,pow_succ,mul_neg_one,map_neg,rating_neg]
    exact ih

theorem sign_ne (k : ℕ) : sign k ≠ 0 := by
  simp [sign]

theorem same {k : ℕ} (h : lift n A = lift m (sign k • B)) : colNorm A = colNorm B := by
  have he := congrArg colNorm h
  rwa [norm_lift,norm_lift,norm_scale,sign_rating,one_mul] at he

namespace Frame

variable {f : Frame}

theorem exact_projection (h : OpenSlot.Carries (f.word a b c) true) :
    ∃ m : ℕ, moment (f.word a b c) = (m : ℤ)+1 ∧
      ∀ e, f.splitR a b c e = sign (f.word a b c).length • f.splitL m a e := by
  obtain ⟨k,hk⟩ := (OpenSlot.carries_iff_phase _).mp h
  refine ⟨k,OpenSlot.link_phase_index hk,?_⟩
  intro e
  rw [← right_eq,h.right hk,phase,mul_smul,mul_smul_comm,mul_smul_comm,← left_eq]
  rfl

theorem crossed (f : Frame)
    (h : colNorm (part f.g false * f.right (!f.g)) = colNorm (part f.g false * f.left f.g))
    (k : colNorm (part f.g false * f.right f.g) = colNorm (part f.g false * f.left (!f.g))) :
    f.equalNorm := by
  intro d
  by_cases he : d = f.g
  · rw [he]; exact k
  · rw [show d = !f.g by revert he; generalize f.g = b; cases d <;> cases b <;> decide,Bool.not_not]
    exact h

end Frame

end
end Burau4.Compass.Match
