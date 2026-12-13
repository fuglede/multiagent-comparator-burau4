import Proofs.CompassMatchParts

/-! Cut a word with three alternating slots just before the middle slot. The two sides of the cut have degree costs independent of all three lengths. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

structure Frame where
  u : List Bool
  v : List Bool
  w : List Bool
  z : List Bool
  g : Bool

namespace Frame

variable (f : Frame)

def front (a : ℕ) := f.u ++ (run (!f.g) a ++ f.v)
def rear (c : ℕ) := f.w ++ (run (!f.g) c ++ f.z)
def word (a b c : ℕ) := f.front a ++ (run f.g b ++ f.rear c)

def outer := f.u.length + f.v.length + f.w.length + f.z.length
def distance (a : ℕ) := f.u.length + f.v.length + 2 + 6*a

def back (a : ℕ) := pull f.v * (inverseRun (!f.g) a * pull f.u)

def left (d : Bool) := pull f.v * (part (!f.g) d * (pull f.u * OpenSlot.vec true))
def right (d : Bool) := pencil f.w * (part (!f.g) d * OpenSlot.rightSide f.z)

def leftBound := f.u.length + f.v.length + 9
def rightBound := f.w.length + f.z.length + 5

theorem left_cap (e d : Bool) : cap f.leftBound (part f.g e * f.left d) := by
  have hh : cap 1 (OpenSlot.vec true) := OpenSlot.vec_degree true
  exact ((part_degree f.g e).mul ((pull_bound f.v).mul
    ((part_degree _ _).mul ((pull_bound f.u).mul hh)))).mono (by unfold leftBound; omega)

theorem right_cap (e d : Bool) : cap f.rightBound (part f.g e * f.right d) := by
  have hh : cap (f.z.length+1) (OpenSlot.rightSide f.z) :=
    OpenSlot.prod_degree (pencil_degree f.z) (OpenSlot.vec_degree true)
  have hw : cap f.w.length (pencil f.w) := pencil_degree _
  exact ((part_degree f.g e).mul (hw.mul ((part_degree _ _).mul hh))).mono
    (by unfold rightBound; omega)

theorem back_spec (a : ℕ) : f.back a * pencil (f.front a) = disc • lift (f.distance a) 1 := by
  rw [back,front,pencil_append,pencil_append,mul_assoc,mul_assoc,← mul_assoc (pull f.u),
    pull_spec,lift,smul_mul_assoc,one_mul,mul_smul_comm,← mul_assoc (inverseRun _ _),
    inverse_run,lift,smul_mul_assoc,smul_mul_assoc,one_mul,mul_smul_comm,mul_smul_comm,
    mul_smul_comm,pull_spec,lift,lift,smul_comm _ disc,← mul_smul,← mul_smul,← mul_smul,
    mul_assoc disc,mul_assoc disc,← pow_add,← pow_add]
  rw [← mul_smul,distance,show f.u.length+1+6*a+(f.v.length+1) =
    f.u.length+f.v.length+2+6*a by omega]

theorem back_cancel (a : ℕ) {M N : PM} (h : f.back a * M = f.back a * N) : M = N := by
  have hn : (f.back a).det ≠ 0 := by
    have hh := congrArg Matrix.det (f.back_spec a)
    rw [det_mul,lift,det_smul,det_smul,det_one,mul_one] at hh
    apply left_ne_zero_of_mul (b := (pencil (f.front a)).det)
    rw [hh]
    exact mul_ne_zero (pow_ne_zero _ disc_ne)
      (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
  have he := congrArg (fun Z => (f.back a).adjugate * Z) h
  simp only [← mul_assoc,adjugate_mul,smul_mul_assoc,one_mul] at he
  exact smul_right_injective PM hn he

end Frame

end
end Burau4.Compass.Match
