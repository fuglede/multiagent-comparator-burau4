import Proofs.CompassMatchThree

/-! Equality at the maximum line pairing is equivalent to an intertwining identity for either direction. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

def sends (w : List Bool) (d e : Bool) :=
  OpenSlot.axis e * pencil w = pencil w * OpenSlot.axis d

theorem on_seed (d : Bool) : OpenSlot.axis d * OpenSlot.vec d = disc • OpenSlot.vec d := by
  have he := OpenSlot.axis_pick d (OpenSlot.vec d)
  have hh : OpenSlot.vec d * pick = OpenSlot.vec d := by cases d <;> simp [OpenSlot.vec,pick]
  have hr : OpenSlot.read d (OpenSlot.vec d) = disc := by
    cases d <;> simp [OpenSlot.vec,OpenSlot.read,disc] <;> ring
  rwa [hh,hr] at he

theorem sends_iff (w : List Bool) (d e : Bool) :
    sends w d e ↔ part e false * (pencil w * OpenSlot.vec d) = 0 := by
  constructor
  · intro h
    unfold sends at h
    rw [part,ite_eq_right (by decide),sub_mul,smul_mul_assoc,one_mul,← mul_assoc,h,
      mul_assoc,on_seed,mul_smul_comm,sub_self]
  · intro h
    exact OpenSlot.intertwine_of_image (m := w) (b := e) (d := d)
      (Cusp.line_image (d := e) h (picked d _))

theorem off_iff {M : PM} (hm : isometry M) (d e : Bool) :
    part e false * (M * OpenSlot.vec d) = 0 ↔ pairing e (M * OpenSlot.vec d) = delta := by
  have he := norm_plane e (picked d M)
  rw [hm,norm_vec,← sub_mul] at he
  constructor
  · intro h
    rw [h,show colNorm 0 = 0 by simp [colNorm,LaurentNorm.norm,LaurentNorm.scalar]] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right base_ne)).symm
  · intro h
    apply picked_zero (by rw [mul_assoc,picked])
    rw [he,← pairing,h,sub_self,zero_mul]

theorem sends_pull (w : List Bool) (d e : Bool) :
    sends w d e ↔ pairing d (pull w * OpenSlot.vec e) = delta := by
  rw [← off_iff (norm_pull w)]
  have he : part e false * pencil w = pencil w * part d false ↔ sends w d e := by
    simp [part,sends,sub_mul,mul_sub]
  constructor
  · intro h
    rw [← (OpenSlot.cancel_prefix w),mul_zero,← mul_assoc,← he.mpr h,mul_assoc,← mul_assoc (pencil w),
      unpull,right_lift,one_mul,left_lift,part,ite_eq_right (by decide),sub_mul,smul_mul_assoc,
      one_mul,on_seed,sub_self,lift_zero]
  · intro h
    have hh := Cusp.line_image (d := d) h (picked e _)
    have ht := congrArg (fun Z : PM => pencil w * Z) hh
    rw [mul_smul_comm,← mul_assoc,unpull,right_lift,one_mul,mul_smul_comm] at ht
    have hn : OpenSlot.read d (pull w * OpenSlot.vec e) ≠ 0 := by
      intro hz
      have := (pull_good w e d).ne
      simp [hz,rating,LaurentNorm.scalar] at this
    apply (sends_iff _ _ _).mpr
    apply smul_right_injective PM hn
    dsimp only
    rw [← mul_smul_comm,← ht,mul_smul_comm,left_lift,part,ite_eq_right (by decide),
      sub_mul,smul_mul_assoc,one_mul,on_seed,sub_self,lift_zero,smul_zero,smul_zero]

end
end Burau4.Compass.Match
