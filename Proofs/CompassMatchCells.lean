import Proofs.CompassMatchOrthogonal

/-! Compute the squared norms of the two outer components after projection to the middle plane. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


def isometry (M : PM) := ∀ A, colNorm (M*A) = colNorm A
def pairing (d : Bool) (A : PM) := rating (OpenSlot.read d A)

theorem line_norm {U V : PM} (hu : isometry U) (d g : Bool) :
    colNorm (part g false * (U * (part d true * (V * OpenSlot.vec true)))) =
      pairing d (V * OpenSlot.vec true) * (delta - pairing g (U * OpenSlot.vec d)) * base := by
  have he := OpenSlot.axis_pick d (V * OpenSlot.vec true)
  rw [picked] at he
  rw [show part d true = OpenSlot.axis d from rfl,he,mul_smul_comm,mul_smul_comm,norm_scale,
    norm_plane g (picked _ _),hu,norm_vec]
  unfold pairing
  ring

theorem plane_norm {U V : PM} (hu : isometry U) (hv : isometry V) (d g : Bool)
    (hz : part g true * (U * (part d false * (V * OpenSlot.vec true))) = 0) :
    colNorm (part g false * (U * (part d false * (V * OpenSlot.vec true)))) =
      delta * (delta - pairing d (V * OpenSlot.vec true)) * base := by
  have he := congrArg (fun Z => Z * (U * (part d false * (V * OpenSlot.vec true)))) (part_sum g)
  change (_ + _) * _ = _ * _ at he
  rw [add_mul,hz,zero_add,smul_mul_assoc,one_mul] at he
  rw [he,norm_scale,hu,norm_plane d (picked _ _),hv,norm_vec]
  unfold delta pairing
  ring

namespace Frame

variable (f : Frame)

def x := pairing (!f.g) (OpenSlot.rightSide f.z)
def y := pairing (!f.g) (pull f.u * OpenSlot.vec true)
def p := pairing f.g (pencil f.w * OpenSlot.vec (!f.g))
def q := pairing f.g (pull f.v * OpenSlot.vec (!f.g))

def equalNorm := ∀ d, colNorm (part f.g false * f.right d) =
  colNorm (part f.g false * f.left (!d))

def silent := part f.g true * f.right false = 0 ∧ part f.g true * f.left false = 0

theorem silent_cells (h : f.silent) :
    colNorm (part f.g false * f.right true) = f.x * (delta - f.p) * base ∧
    colNorm (part f.g false * f.right false) = delta * (delta - f.x) * base ∧
    colNorm (part f.g false * f.left true) = f.y * (delta - f.q) * base ∧
    colNorm (part f.g false * f.left false) = delta * (delta - f.y) * base :=
  ⟨line_norm (norm_word _) _ _,plane_norm (norm_word _) (norm_word _) _ _ h.1,
    line_norm (norm_pull _) _ _,plane_norm (norm_pull _) (norm_pull _) _ _ h.2⟩

end Frame

end
end Burau4.Compass.Match
