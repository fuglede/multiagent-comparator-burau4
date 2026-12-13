import Proofs.CompassPivotRigidity

/-! The product of a cleared inverse and a word preserves the polynomial pairing up to a known monomial. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open Match (pull)

theorem reflect_lift (w : List Bool) :
    reflectM (w.length + (w.length+2)) (Match.lift (w.length+1) 1) = Match.lift (w.length+1) 1 := by
  apply Matrix.ext; intro i j
  by_cases h : i = j
  · have hn : w.length+1 ≤ w.length+(w.length+2) := by omega
    simp [h,reflectM,Match.lift,reflect_monomial,revAt_le hn,show w.length+(w.length+2)-(w.length+1) =
      w.length+1 by omega]
  · simp [h,reflectM,Match.lift]

theorem pull_energy (w : List Bool) (U V : PM) :
    energy (pull w * U) (reflectM (w.length+2) (pull w) * V) = X^(w.length+2) * energy U V := by
  apply mul_left_cancel₀ (pow_ne_zero w.length X_ne_zero)
  rw [← OpenSlot.energy_path,← mul_assoc,← mul_assoc (reflectM _ _),
    ← reflectM_mul (pencil_degree _) (Match.pull_bound _),Match.unpull,reflect_lift,
    Match.right_lift,Match.right_lift,one_mul,one_mul,Match.lift,Match.lift,OpenSlot.energy_scale,Match.dual_scale,
    ← mul_assoc,← mul_assoc (X^w.length),← pow_add,← pow_add,
    show w.length+1+(w.length+1) = w.length+(w.length+2) by omega]

def relative (u v : List Bool) := pull v * pencil u

theorem relative_cap (u v : List Bool) : Match.cap (v.length+2+u.length) (relative u v) :=
  (Match.pull_bound v).mul (pencil_degree u)

theorem relative_energy (u v : List Bool) (U V : PM) :
    energy (relative u v * U) (reflectM (v.length+2+u.length) (relative u v) * V) =
      X^(v.length+2+u.length) * energy U V := by
  rw [relative,reflectM_mul (Match.pull_bound v) (pencil_degree u),
    mul_assoc,mul_assoc,pull_energy,OpenSlot.energy_path,pow_add X (v.length+2) u.length,mul_assoc]

end
end Burau4.Compass.Pivot
