import Proofs.CompassPivotTriangle

/-! An equality of projective images gives a relation between conjugates of a triangle in the reflection model. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open ReflectionWords

theorem liftP_power (k : ℕ) (A : PM) : liftP (Match.lift k A) = u^k • liftP A := by
  change (Match.lift k A).map incl = u^k • A.map incl
  apply Matrix.ext; intro i j
  simp [Match.lift,incl_X]

theorem tag_frame (w : List Bool) :
    u^2 • ((ReflectionWords.eval (tag w)).val * (frame none * liftP (pencil w))) =
      frame none * liftP (pencil w * pencil (OpenSlot.cube true)) := by
  have hh := congrArg Units.val (tag_conjugate w)
  rw [Units.val_mul,Units.val_mul] at hh
  rw [map_mul,← mul_assoc (frame none),← transfer,mul_smul_comm,smul_comm,
    ← mul_assoc,hh,mul_assoc,← mul_smul_comm,triangle_frame,← mul_assoc,
    smul_mul_assoc]

theorem icon_frame (w : List Bool) :
    frame none * liftP (icon w) = u^(2+(w.length+1)) •
      ((ReflectionWords.eval (tag w)).val * frame none) := by
  rw [icon,map_mul,← mul_assoc,← tag_frame,smul_mul_assoc,mul_assoc,mul_assoc,
    ← map_mul,Match.unpull,liftP_power,map_one,mul_smul_comm,mul_one,mul_smul_comm,← mul_smul,
    ← pow_add]

theorem sameLine.tag_eq {l r : List Bool} (h : sameLine l r true) :
    ReflectionWords.eval (tag l) = ReflectionWords.eval (tag r) := by
  have he := congrArg (fun Z => frame none * liftP Z) h.icon_eq
  rw [liftP_power,liftP_power,mul_smul_comm,mul_smul_comm,icon_frame,icon_frame,
    ← mul_smul,← mul_smul,← pow_add,← pow_add,
    show r.length+1+(2+(l.length+1)) = l.length+1+(2+(r.length+1)) by omega] at he
  have hh := smul_right_injective M (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz)) he
  have hz := congrArg (fun Z => Z * (frame none).adjugate) hh
  simp only [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one] at hz
  exact Units.ext (smul_right_injective M (frame_det _) hz)

end
end Burau4.Compass.Pivot
