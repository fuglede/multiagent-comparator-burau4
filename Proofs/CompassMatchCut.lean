import Proofs.CompassMatchFrame

/-! The return equation after projecting onto each of the two eigenspaces of the middle block. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

theorem left_lift (A B : PM) (t : ℕ) : A * lift t B = lift t (A * B) := mul_smul_comm _ _ _

theorem right_lift (A B : PM) (t : ℕ) : lift t A * B = lift t (A * B) := smul_mul_assoc _ _ _

theorem lift_sum (t : ℕ) (A B : PM) : lift t (A+B) = lift t A + lift t B := smul_add _ _ _

theorem lift_swap (n m : ℕ) (A : PM) : lift n (lift m A) = lift (n+m) A := (lift_add _ _ _).symm

namespace Frame

variable (f : Frame)

theorem rear_eq (c : ℕ) :
    disc • OpenSlot.rightSide (f.rear c) = f.right (!f.g) + lift (6*c) (f.right f.g) := by
  rw [rear,OpenSlot.rightSide,pencil_append,pencil_append,mul_assoc,mul_assoc,
    ← OpenSlot.rightSide,← mul_smul_comm,← smul_mul_assoc,run_eq,Bool.not_not,add_mul,
    right_lift,mul_add,left_lift]
  rfl

theorem front_eq (a : ℕ) :
    f.back a * OpenSlot.vec true = f.left f.g + lift (6*a) (f.left (!f.g)) := by
  rw [back,mul_assoc,mul_assoc,inverseRun,Bool.not_not,add_mul,right_lift,mul_add,left_lift]
  rfl

def splitR (a b c e) :=
  packet (f.distance a + cost f.g e (6*b)) (6*c)
    (part f.g e * f.right (!f.g)) (part f.g e * f.right f.g)

def splitL (m a : ℕ) (e : Bool) :=
  packet m (6*a) (part f.g e * f.left f.g) (part f.g e * f.left (!f.g))

theorem right_eq (a b c : ℕ) (e : Bool) :
    part f.g e * (f.back a * OpenSlot.rightSide (f.word a b c)) = f.splitR a b c e := by
  rw [word,OpenSlot.rightSide,pencil_append,pencil_append,mul_assoc,mul_assoc,
    ← OpenSlot.rightSide,← mul_assoc (f.back a),back_spec,smul_mul_assoc,right_lift,one_mul,
    lift,smul_comm disc,← mul_smul_comm,rear_eq,← lift,left_lift,← mul_assoc (part f.g e),
    run_part,right_lift,lift_swap,mul_add,left_lift,splitR,packet_eq]

theorem left_eq (a m : ℕ) (e : Bool) :
    part f.g e * (f.back a * lift m (OpenSlot.vec true)) = f.splitL m a e := by
  rw [left_lift,front_eq,left_lift,mul_add,left_lift,splitL,packet_eq]

end Frame

end
end Burau4.Compass.Match
