import Proofs.CompassMatchClassification

/-! Two distinct returns already match the plane coefficients. In the line equation the two extreme terms are related by a monomial. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


variable {A B C D : PM} {g : Bool} {t : ℤ[X]}

theorem two_plane (ht : t ≠ 1) (h : moving g false A B C D 1)
    (k : moving g false A B C D t) : A = C ∧ B = D := by
  simp [moving] at h k
  have he : (t-1) • B = (t-1) • D := by
    rw [sub_smul,sub_smul,one_smul,one_smul]
    calc
      _ = A + t • B - (A+B) := by abel_nf
      _ = C + t • D - (C+D) := by rw [h,k]
      _ = _ := by abel_nf
  have hh := smul_right_injective PM (sub_ne_zero.mpr ht) he
  exact ⟨add_right_cancel (hh ▸ h : A + D = C + D),hh⟩

theorem two_line (ht : t ≠ 1) (h : A + B = C + D)
    (k : t • (A+t • B) = C+t • D) : t • B = -C := by
  apply smul_right_injective PM (sub_ne_zero.mpr ht)
  dsimp only
  rw [sub_smul,sub_smul,one_smul,one_smul,smul_neg]
  have hh := congrArg (t • ·) h
  rw [smul_add,smul_add] at hh
  rw [smul_add] at k
  calc
    _ = (t • A + t • (t • B)) - (t • A + t • B) := by abel_nf
    _ = _ := by rw [hh,k]; abel_nf

theorem two_axis (ht : t ≠ 1) (h : moving g true A B C D 1)
    (k : moving g true A B C D t) :
    if g then t • D = -A else t • B = -C := by
  cases g <;> simp [moving, -smul_add] at h k ⊢
  · exact two_line ht h k
  · exact two_line ht h.symm k.symm

namespace Frame

variable {f : Frame}

theorem dead_line (h : ¬ f.live) : part f.g true * f.right false = 0 := by
  rcases inactive h with hz|hw
  · rw [right,hz,mul_zero,mul_zero]
  · have hh := ((sends_iff _ _ _).mpr hw).part_eq true
    rw [right,← mul_assoc,hh,mul_assoc,← mul_assoc (part _ _),part_mul,ite_eq_right (by decide),
      zero_mul,mul_zero]

end Frame

end
end Burau4.Compass.Match
