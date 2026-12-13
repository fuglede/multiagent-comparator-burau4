import Proofs.CompassSlotData
import Proofs.CompassRoundRun

/-! The two eigenspaces of the first slot separate the two
coefficients of the second slot. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def part (e : Bool) : PM := if e then projector else planePart

def tailCol (m r : List Bool) (d : Bool) (j : ℕ) :=
  pencil m * (pencil (List.replicate (6*j) d) * firstCol r)

theorem part_power (e : Bool) (i : ℕ) :
    part e * pencil (extra i) = factor e i • part e := by
  apply smul_right_injective PM disc_ne
  dsimp only
  rw [← mul_smul_comm,split_power,mul_add,mul_smul_comm]
  have h₁ : projector * planePart = 0 := by
    rw [planePart,mul_sub,mul_smul_comm,mul_one,proj_square,sub_self]
  have h₂ : planePart * projector = 0 := by
    rw [planePart,sub_mul,smul_mul_assoc,one_mul,proj_square,sub_self]
  have h₃ : planePart * planePart = disc • planePart := by
    rw [show planePart * planePart = planePart * (disc • (1 : PM) - projector) from rfl,
      mul_sub,mul_smul_comm,mul_one,h₂,sub_zero]
  cases e
  · simp [part,factor,cost,h₂,h₃,smul_comm disc]
  · simp [part,factor,cost,h₁,proj_square,show scale6 0 = 1 by simp [scale6]]

variable {l m r : List Bool} {d : Bool} {i j a b : ℕ}

theorem factor_balance (he : balance d i j = balance d a b) (e : Bool) :
    factor d b * factor e i * factor (d == e) j =
    factor d j * factor e a * factor (d == e) b := by
  unfold factor
  rw [← scale6_add,← scale6_add,← scale6_add,← scale6_add]
  congr 1
  cases d <;> cases e <;> simp [balance,cost] at he ⊢ <;> omega

private theorem scale_equiv {x y z t : ℤ[X]} (hx : x ≠ 0) (ht : t ≠ 0) (h : x*z=y*t) (V W : PM) :
    x • V = y • W ↔ t • V = z • W := by
  rw [← (smul_right_injective PM ht).eq_iff (a := x • V)]
  change t • x • V = t • y • W ↔ _
  rw [smul_comm t x,smul_comm t y,← mul_smul y t,← h,mul_smul]
  exact (smul_right_injective PM hx).eq_iff

theorem swap_scales {e : Bool} (he : balance d i j = balance d a b) (V W : PM) :
    (factor d b * factor e i) • V = (factor d j * factor e a) • W ↔
    factor (d == e) b • V = factor (d == e) j • W := by
  exact scale_equiv (mul_ne_zero (factor_ne _ _) (factor_ne _ _)) (factor_ne _ _)
    (factor_balance he e) V W

theorem firstCol_word (l m r : List Bool) (d : Bool) (i j : ℕ) :
    firstCol (word l m r d i j) = pencil l * (pencil (extra i) * tailCol m r d j) := by
  simp only [word,firstCol,pencil_append,tailCol,mul_assoc]

theorem cancel_prefix {A B : PM} (l : List Bool) :
    pencil l * A = pencil l * B ↔ A = B := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have he := congrArg (fun Z => (pencil l).adjugate * Z) h
  simp only [← mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,one_mul] at he
  exact smul_right_injective PM (det_ne l) he

theorem parts_eq (V W : PM) : V = W ↔ ∀ e, part e * V = part e * W := by
  refine ⟨fun h _ => by rw [h],fun h => ?_⟩
  have he := h false
  change planePart * V = planePart * W at he
  rw [planePart,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,
    show projector * V = projector * W from h true,sub_left_inj] at he
  exact smul_right_injective PM disc_ne he


theorem projected_iff (he : balance d i j = balance d a b) :
    factor d b • firstCol (word l m r d i j) = factor d j • firstCol (word l m r d a b) ↔
    ∀ e, factor (d == e) b • (part e * tailCol m r d j) =
         factor (d == e) j • (part e * tailCol m r d b) := by
  rw [firstCol_word,firstCol_word,← mul_smul_comm,← mul_smul_comm _ (pencil l),cancel_prefix,parts_eq]
  apply forall_congr'
  intro e
  rw [mul_smul_comm,mul_smul_comm,← mul_assoc,← mul_assoc,part_power,part_power,
    smul_mul_assoc,smul_mul_assoc,← mul_smul,← mul_smul]
  exact swap_scales he _ _

end
end Burau4.Compass.OpenSlot
