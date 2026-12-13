import Proofs.CompassPivotRecovery

/-! Fold a disagreement at the first letter into a transport between opposite lines. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


theorem seam_pair (a : Bool) :
    step X a * seam * step X a = (X^(1+a.toNat) : ℤ[X]) • step X (!a) := by
  cases a <;> simp [seam,step] <;> (repeat' apply And.intro) <;> ring

theorem seam_axis (d : Bool) :
    OpenSlot.axis (!d) * seam = seam * OpenSlot.axis d := by
  cases d <;> simp [seam,OpenSlot.axis,projector,qLine,jump] <;>
    (repeat' apply And.intro) <;> ring

def join (a : Bool) (l r : List Bool) := back r ++ a::l

theorem seam_join (a : Bool) (l r : List Bool) :
    relative ((!a)::l) (a::r) =
      Match.lift (!a).toNat (seam * pencil (join a l r)) := by
  apply (OpenSlot.cancel_prefix (a::r)).mp
  rw [relative,← mul_assoc,Match.unpull,Match.right_lift,one_mul,Match.left_lift,
    pencil_cons,pencil_cons,join,pencil_append,pencil_cons,← mul_assoc seam,
    mul_assoc (step X a) (pencil r),← mul_assoc (pencil r),← mul_assoc (pencil r),
    seam_path,smul_mul_assoc,mul_smul_comm,← mul_assoc seam,← mul_assoc,
    ← mul_assoc,seam_pair,smul_mul_assoc,Match.lift,Match.lift,← mul_smul,← mul_smul,← pow_add,← pow_add]
  congr 2
  cases a <;> simp
  omega

end
end Burau4.Compass.Pivot
