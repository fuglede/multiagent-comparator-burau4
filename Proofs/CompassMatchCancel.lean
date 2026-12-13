import Proofs.CompassMatchPairs

/-! Paired line transports cancel an arbitrary common increment. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


variable {u : List Bool} {d : Bool}

theorem run_add (d : Bool) (a i : ℕ) :
    pencil (run d (a+i)) = pencil (run d a) * pencil (run d i) := by
  rw [run,Nat.mul_add,List.replicate_add,pencil_append]; rfl

theorem sends.start (h : sends u d true) (k : ℕ) :
    planePart * pencil u * pencil (run d k) =
      lift (cost d false (6*k)) (planePart * pencil u) := by
  change part true false * _ * _ = lift _ (part true false * _)
  rw [h.part_eq,mul_assoc,run_part,left_lift]

theorem sends.finish (h : sends u true d) (k : ℕ) :
    pencil (run d k) * (pencil u * OpenSlot.vec true) =
      lift (cost d true (6*k)) (pencil u * OpenSlot.vec true) := by
  have he : part d true * (pencil u * OpenSlot.vec true) = disc • (pencil u * OpenSlot.vec true) := by
    rw [← mul_assoc,h.part_eq,mul_assoc]
    change pencil u * (OpenSlot.axis true * _) = _
    rw [on_seed,mul_smul_comm]
  have hg := (sends_iff _ _ _).mp h
  apply smul_right_injective PM disc_ne
  dsimp only
  rw [← smul_mul_assoc,run_eq,add_mul,right_lift]
  cases d
  · rw [Bool.not_false,hg,zero_add,he,lift,smul_comm]; rfl
  · rw [Bool.not_true,he,hg,lift_zero,add_zero]
    simp [lift,cost]

namespace Frame

def test (f : Frame) (a b c : ℕ) :=
  planePart * pencil f.u * pencil (run (!f.g) a) * pencil f.v * pencil (run f.g b) *
    pencil f.w * pencil (run (!f.g) c) * (pencil f.z * OpenSlot.vec true)

theorem test_iff (f : Frame) (a b c : ℕ) :
    OpenSlot.Carries (f.word a b c) true ↔ f.test a b c = 0 := by
  simp only [OpenSlot.Carries,test,word,front,rear,pencil_append,mul_assoc]

variable {f : Frame}

theorem first_pair (hz : sends f.z true (!f.g)) (hv : sends f.v f.g (!f.g)) (a b c i : ℕ) :
    f.test (a+i) (b+i) (c+i) =
      lift (6*i+cost (!f.g) true (6*i)) (f.test a b c) := by
  have ht := sends.cancel (d := !f.g) (u := f.v) (by rwa [Bool.not_not]) i
  rw [Bool.not_not] at ht
  rw [test,run_add,add_comm b,run_add,run_add]
  have he (A : PM) : pencil (run (!f.g) i) * (pencil f.v * (pencil (run f.g i) * A)) =
      lift (6*i) (pencil f.v * A) := by
    rw [← mul_assoc,← mul_assoc,ht,right_lift]
  simp only [mul_assoc,hz.finish,he,left_lift,right_lift,lift_swap,test,Nat.add_assoc]

theorem second_pair (hu : sends f.u (!f.g) true) (hw : sends f.w (!f.g) f.g) (a b c i : ℕ) :
    f.test (a+i) (b+i) (c+i) =
      lift (cost (!f.g) false (6*i)+6*i) (f.test a b c) := by
  rw [test,add_comm a,add_comm c,run_add,run_add,run_add,← mul_assoc (planePart * pencil f.u) (pencil (run _ i)),
    hu.start]
  have he (A : PM) : pencil (run f.g i) * (pencil f.w * (pencil (run (!f.g) i) * A)) =
      lift (6*i) (pencil f.w * A) := by
    rw [← mul_assoc,← mul_assoc,hw.cancel,right_lift]
  simp only [mul_assoc,he,left_lift,right_lift,lift_swap,test]

end Frame

end
end Burau4.Compass.Match
