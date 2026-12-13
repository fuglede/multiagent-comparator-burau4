import Proofs.CompassMatchInverse

/-! The two components propagate through sixfold powers with different exponents. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

def part (d e : Bool) : PM :=
  if e then OpenSlot.axis d else disc • (1 : PM) - OpenSlot.axis d

def run (d : Bool) (k : ℕ) := List.replicate (6*k) d

def inverseRun (d : Bool) (k : ℕ) := part d (!d) + lift (6*k) (part d d)

theorem part_sum (d : Bool) : part d true + part d false = disc • (1 : PM) := by
  simp [part]

theorem part_mul (d e f : Bool) :
    part d e * part d f = if e = f then disc • part d e else 0 := by
  have he : OpenSlot.axis d * OpenSlot.axis d = disc • OpenSlot.axis d := by
    cases d
    · simp [OpenSlot.axis,qLine,disc,jump]
      (repeat' apply And.intro) <;> ring
    · exact proj_square
  cases e <;> cases f <;>
    simp [part,mul_sub,sub_mul,he]

theorem part_degree (d e : Bool) : cap 2 (part d e) := by
  cases e
  · intro i j
    rw [part,ite_eq_right (by decide),Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (Cusp.axis_degree _ _ _)
    by_cases h : i = j <;> simp [Matrix.one_apply,h,OpenSlot.degree_disc]
  · exact Cusp.axis_degree d

theorem parts_ext {M N : PM} (d : Bool) (h : ∀ e, part d e * M = part d e * N) : M = N := by
  have he := congrArg₂ (· + ·) (h true) (h false)
  rw [← add_mul,← add_mul,part_sum,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul] at he
  exact smul_right_injective PM disc_ne he

theorem run_eq (d : Bool) (k : ℕ) :
    disc • pencil (run d k) = part d d + lift (6*k) (part d (!d)) := by
  cases d
  · exact q_sixes k
  · exact split_power k

theorem run_part (d e : Bool) (k : ℕ) :
    part d e * pencil (run d k) = lift (cost d e (6*k)) (part d e) := by
  apply smul_right_injective PM disc_ne
  dsimp only
  rw [← mul_smul_comm,run_eq,mul_add,lift,mul_smul_comm,part_mul,part_mul]
  cases d <;> cases e <;> simp [cost,lift,smul_comm disc]

theorem inverse_run (d : Bool) (k : ℕ) :
    inverseRun d k * pencil (run d k) = disc • lift (6*k) 1 := by
  rw [inverseRun,add_mul,lift,smul_mul_assoc,run_part,run_part,
    show cost d (!d) (6*k) = 6*k by cases d <;> rfl,show cost d d (6*k) = 0 by cases d <;> rfl,
    lift,lift,lift,pow_zero,one_smul,← smul_add,show part d (!d) + part d d = disc • (1 : PM) by
      cases d; exact part_sum false; rw [add_comm]; exact part_sum true,smul_comm]

end
end Burau4.Compass.Match
