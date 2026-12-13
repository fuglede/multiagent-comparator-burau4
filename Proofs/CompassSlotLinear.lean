import Proofs.CompassSlotProjection

/-! Along a fixed sum or difference, two distinct solutions force
one projected coefficient on each side to vanish. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def fixedPart (d : Bool) : PM := if d then projector else qPlane
def movingPart (d : Bool) : PM := if d then planePart else qLine

theorem affine (m r : List Bool) (d e : Bool) (j : ℕ) :
    disc • (part e * tailCol m r d j) =
      part e * pencil m * fixedPart d * firstCol r +
      scale6 j • (part e * pencil m * movingPart d * firstCol r) := by
  have he : disc • pencil (List.replicate (6*j) d) =
      fixedPart d + scale6 j • movingPart d := by
    cases d
    · exact q_sixes j
    · exact split_power j
  rw [tailCol,← mul_smul_comm,← mul_smul_comm,← smul_mul_assoc,he]
  simp only [add_mul,mul_add,mul_assoc,smul_mul_assoc,mul_smul_comm]

private theorem linear_iff {j b : ℕ} (hj : j ≠ b) (t : Bool) (A B : PM) :
    factor t b • (A + scale6 j • B) = factor t j • (A + scale6 b • B) ↔
      (if t then B else A) = 0 := by
  have he (V : PM) : scale6 j • V = scale6 b • V ↔ V = 0 := by
    rw [← sub_eq_zero,← sub_smul]
    exact smul_eq_zero.trans (or_iff_right (sub_ne_zero.mpr (scale6_inj.ne hj)))
  cases t
  · change scale6 b • _ = scale6 j • _ ↔ A = 0
    rw [smul_add,smul_add,smul_comm (scale6 b) (scale6 j),add_left_inj,eq_comm,he]
  · simp [factor,cost,show scale6 0 = 1 by simp [scale6],he]

/-- Depends only on the middle word, the suffix and the second direction. -/
def Flat (m r : List Bool) (d : Bool) : Prop :=
  ∀ e : Bool, part e * pencil m *
    (if d == e then movingPart d else fixedPart d) * firstCol r = 0

variable {l m r : List Bool} {d : Bool} {i j a b : ℕ}

theorem flat_iff (he : balance d i j = balance d a b) (hj : j ≠ b) :
    factor d b • firstCol (word l m r d i j) = factor d j • firstCol (word l m r d a b) ↔
    Flat m r d := by
  rw [projected_iff he,Flat]
  apply forall_congr'
  intro e
  rw [← (smul_right_injective PM disc_ne).eq_iff]
  rw [smul_comm disc (factor _ b),smul_comm disc (factor _ j),affine,affine,linear_iff hj]
  split <;> rfl


theorem flat_transfer (hw : pencil (word l m r d i j) 0 0 = 0)
    (h : Flat m r d) (he : balance d i j = balance d a b) :
    pencil (word l m r d a b) 0 0 = 0 := by
  by_cases hj : j = b
  · have hi : i = a := by cases d <;> simp [balance] at he <;> omega
    rwa [← hj,← hi]
  have hc := (flat_iff (l := l) he hj).mpr h
  have hz := congrArg (fun Z : PM => Z 0 0) hc
  simp only [Matrix.smul_apply,smul_eq_mul,firstCol_zero,hw,mul_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (factor_ne _ _)

theorem unique_or_all (hw : pencil (word l m r d i j) 0 0 = 0) :
    (∀ a b, pencil (word l m r d a b) 0 0 = 0 → i = a ∧ j = b) ∨
    (Flat m r d ∧ ∀ a b, pencil (word l m r d a b) 0 0 = 0 ↔
      balance d i j = balance d a b) := by
  by_cases hf : Flat m r d
  · exact .inr ⟨hf,fun _ _ => ⟨fun hz => (collision hw hz).1,flat_transfer hw hf⟩⟩
  left
  intro a b hr
  obtain ⟨he,hc⟩ := collision hw hr
  have hj : j = b := by
    by_contra hn
    exact hf ((flat_iff he hn).mp hc)
  exact ⟨by cases d <;> simp [balance] at he <;> omega,hj⟩

end
end Burau4.Compass.OpenSlot
