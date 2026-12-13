import Proofs.CompassMatchGrowth

/-! Quadratic interpolation with matrix coefficients over the polynomial ring. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


def quad (A B C : PM) (x : ℤ[X]) := A + x • B + x^2 • C

variable {A B C D : PM} {x y z : ℤ[X]}

theorem difference (h : x ≠ y) (hx : quad A B C x = 0) (hy : quad A B C y = 0) :
    B + (x+y) • C = 0 := by
  apply smul_right_injective PM (sub_ne_zero.mpr h)
  dsimp only
  rw [smul_add,← mul_smul,show (x-y)*(x+y) = x^2-y^2 by ring,sub_smul,sub_smul,smul_zero]
  unfold quad at hx hy
  rw [sub_add_sub_comm,sub_eq_zero]
  apply add_left_cancel (a := A)
  rw [← add_assoc,← add_assoc,hx,hy]

theorem quadratic (h : x ≠ y) (g : y ≠ z) (f : x ≠ z)
    (hx : quad A B C x = 0) (hy : quad A B C y = 0) (hz : quad A B C z = 0) :
    ∀ t, quad A B C t = 0 := by
  have ha := difference h hx hy
  have hb := difference f hx hz
  have he := sub_eq_zero.mpr (add_left_cancel (ha.trans hb.symm))
  rw [← sub_smul,add_sub_add_left_eq_sub] at he
  have hc := (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr g)
  simp [hc] at ha
  simp [quad,hc,ha] at hx ⊢
  exact hx

def moving (g e : Bool) (A B C D : PM) (x : ℤ[X]) : Prop :=
  (if e && !g then x • (A + x • B) else A + x • B) =
    (if e && g then x • (C + x • D) else C + x • D)

theorem is_quad (g e : Bool) (A B C D : PM) :
    ∃ U V W, ∀ x, moving g e A B C D x ↔ quad U V W x = 0 := by
  cases e
  · refine ⟨A-C,B-D,0,fun x => ?_⟩
    simp [moving,quad,smul_sub,sub_add_sub_comm,sub_eq_zero]
  · cases g
    · refine ⟨-C,A-D,B,fun x => ?_⟩
      simp only [moving,quad,Bool.not_false,Bool.and_true,Bool.and_false,Bool.false_eq_true,
        ↓reduceIte,smul_sub,smul_add,← mul_smul,← pow_two]
      rw [← sub_eq_zero]
      abel_nf
    · refine ⟨A,B-C,-D,fun x => ?_⟩
      simp only [moving,quad,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,
        ↓reduceIte,smul_sub,smul_add,← mul_smul,← pow_two,smul_neg]
      rw [← sub_eq_zero]
      abel_nf

end
end Burau4.Compass.Match
