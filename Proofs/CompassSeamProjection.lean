import Proofs.CompassCyclicGap

/-! The two rank-one operators are conjugate by the seam.
A scalar square forces an exact relation between the two entries. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def opposite (r : List Bool) := ((-jump) * pencil (back r)).trace

theorem seam_projector :
    seam * projector * seam = (X^2 : ℤ[X]) • (-jump) := by
  simp [seam,projector,jump]
  (repeat' apply And.intro) <;> ring

theorem Square.seam_identity {l : List Bool} (h : Square l) :
    (X^l.length : ℤ[X]) • (pencil l * seam) =
      (X^(high l * 2) : ℤ[X]) • (seam * pencil (back l)) := by
  exact match_seam (l := l) (r := l) (by rw [pencil_append,← pow_two,h.eq])

theorem Square.link_identity {l : List Bool} (h : Square l) :
    X^l.length * bridge false false l = X^(high l * 2) * opposite l := by
  have he := congrArg (fun A : PM => (seam * projector * A).trace) h.seam_identity
  simp only [mul_smul_comm,Matrix.trace_smul,smul_eq_mul] at he
  rw [← mul_assoc (seam * projector) seam,seam_projector,smul_mul_assoc,Matrix.trace_smul,
    smul_eq_mul,← mul_assoc (seam * projector) (pencil l),Matrix.trace_mul_cycle,
    ← mul_assoc seam seam,seam_squared,scalar,smul_mul_assoc,one_mul,smul_mul_assoc,
    Matrix.trace_smul,smul_eq_mul,proj_trace,mul_left_comm,mul_left_comm (X ^ (high l * 2))] at he
  exact mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) he

theorem opposite_cons (r : List Bool) : opposite (true::r) = -X * opposite r := by
  have hj : step X false * (-jump) = (-X : ℤ[X]) • (-jump) := by
    simp [step,jump]; (repeat' apply And.intro) <;> ring
  rw [opposite,show back (true::r) = back r ++ [false] by simp [back],pencil_append,
    pencil_cons,show pencil [] = 1 from rfl,mul_one,← mul_assoc,Matrix.trace_mul_cycle,
    hj,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
  rfl

end
end Burau4.Compass
