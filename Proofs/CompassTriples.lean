import Proofs.CompassOppositeSlots

/-! The two opposite slots can grow in lockstep by triples. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def qLine : PM := -jump
def qPlane : PM := disc • (1 : PM) - qLine

def tripleScale (k : ℕ) : ℤ[X] := (-X^3)^k

theorem tripleScale_ne (k : ℕ) : tripleScale k ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero))

theorem p_triples (k : ℕ) :
    ((-1 : ℤ[X])^k * disc) • pencil (List.replicate (3*k) true) =
      projector + tripleScale k • planePart := by
  have he : step X true ^ 3 * projector = -projector := by
    rw [pow_succ',pow_two,mul_assoc,mul_assoc,proj_right,mul_neg,proj_right,neg_neg,proj_right]
  simp only [pencil,List.map_replicate,List.prod_replicate]
  induction k with
  | zero => simp [tripleScale,planePart]
  | succ k ih =>
    rw [Nat.mul_succ 3 k,add_comm (3*k),pow_add (step X true),pow_succ' (-1 : ℤ[X]) k,mul_assoc,mul_smul,← mul_smul_comm,ih,
      mul_add,he,mul_smul_comm,p_cube_plane,smul_add,neg_one_smul,neg_neg,
      ← mul_smul,← mul_smul,tripleScale,tripleScale,pow_succ (-X^3 : ℤ[X]) k]
    congr 2
    ring

theorem q_triples (k : ℕ) :
    disc • pencil (List.replicate (3*k) false) = qPlane + tripleScale k • qLine := by
  have hf : qLine * qLine = disc • qLine := by
    simp [qLine,disc,jump]
    (repeat' apply And.intro) <;> ring
  have he : step X false ^ 3 * qLine = (-X^3 : ℤ[X]) • qLine := by
    rw [show step X false ^ 3 = 1 - (1+X : ℤ[X]) • qLine by simp [qLine,q_three,sub_eq_add_neg],
      sub_mul,one_mul,smul_mul_assoc,hf,← mul_smul]
    nth_rw 1 [← one_smul (ℤ[X]) qLine]
    rw [← sub_smul]
    rw [show 1 - (1+X)*disc = -X^3 by unfold disc; ring]
  have hg : step X false ^ 3 * qPlane = qPlane := by
    have hz : qLine * qPlane = 0 := by
      rw [qPlane,mul_sub,mul_smul_comm,mul_one,hf,sub_self]
    rw [show step X false ^ 3 = 1 - (1+X : ℤ[X]) • qLine by simp [qLine,q_three,sub_eq_add_neg],
      sub_mul,one_mul,smul_mul_assoc,hz,smul_zero,sub_zero]
  simp only [pencil,List.map_replicate,List.prod_replicate]
  induction k with
  | zero => simp [tripleScale,qPlane]
  | succ k ih =>
    rw [Nat.mul_succ,add_comm,pow_add,← mul_smul_comm,ih,mul_add,hg,mul_smul_comm,he,
      ← mul_smul,tripleScale,tripleScale,pow_succ (-X^3 : ℤ[X]) k]

end
end Burau4.Compass
