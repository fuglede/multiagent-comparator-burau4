import Proofs.CompassPivotCollision

/-! One scalar pairing detects equality of two transported lines. The proportionality factor of the cleared images is a signed power of X. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

variable {l r : List Bool} {d : Bool}

theorem relative_norm (l r : List Bool) : Match.isometry (relative l r) := by
  intro A
  rw [relative,mul_assoc,Match.norm_pull,Match.norm_word]

theorem relative_cancel (l r : List Bool) :
    relative r l * relative l r = scalar (r.length+1+(l.length+1)) := by
  rw [relative,relative,mul_assoc,← mul_assoc (pencil r),Match.unpull,Match.right_lift,one_mul,
    Match.left_lift,Match.pull_spec,← Match.lift_add]
  rfl

theorem relative_vec {x : ℤ[X]} (h : relative l r * OpenSlot.vec d = x • OpenSlot.vec d) :
    Match.lift (r.length+1) (pencil l * OpenSlot.vec d) = x • (pencil r * OpenSlot.vec d) := by
  have he := congrArg (fun Z => pencil r * Z) h
  rw [← mul_assoc,relative,← mul_assoc,Match.unpull,Match.right_lift,one_mul,
    Match.right_lift,mul_smul_comm] at he
  exact he

theorem relative_divides {x : ℤ[X]} (h : relative l r * OpenSlot.vec d = x • OpenSlot.vec d) :
    x ∣ X^(r.length+1+(l.length+1)) := by
  let i : Fin 3 := if d then 0 else 1
  have he : OpenSlot.vec d i 0 = 1 := by cases d <;> rfl
  have hh := congrArg (fun Z : PM => (Z * OpenSlot.vec d) i 0) (relative_cancel l r)
  rw [mul_assoc,h,mul_smul_comm,scalar,smul_mul_assoc,one_mul,
    Matrix.smul_apply,Matrix.smul_apply,he,smul_eq_mul,smul_eq_mul,mul_one] at hh
  exact ⟨_,hh.symm⟩

theorem sameLine_iff :
    sameLine l r d ↔ Match.pairing d (relative l r * OpenSlot.vec d) = Match.delta := by
  rw [← Match.off_iff (relative_norm _ _)]
  refine ⟨sameLine.fixes,fun h => ?_⟩
  obtain ⟨x,hx⟩ := exact_scale h
  exact ⟨X^(r.length+1),x,pow_ne_zero _ X_ne_zero,
    ne_zero_of_dvd_ne_zero (pow_ne_zero _ X_ne_zero) (relative_divides hx),relative_vec hx⟩

theorem sameLine.phase_eq (h : sameLine l r true) :
    ∃ k ≤ r.length+1+(l.length+1), phase r (r.length+1) • OpenSlot.rightSide l = phase l k • OpenSlot.rightSide r := by
  obtain ⟨x,hx⟩ := exact_scale h.fixes
  obtain ⟨k,hk,ha⟩ := (dvd_prime_pow prime_X _).mp (relative_divides hx)
  obtain ⟨t,ht⟩ := ha.symm
  obtain ⟨a,_,he⟩ := Polynomial.isUnit_iff.mp t.isUnit
  rw [← he] at ht
  have hv := relative_vec hx
  rw [← ht,Match.lift] at hv
  have hh := congrArg (fun Z => eval 1 (OpenSlot.read true Z)) hv
  have ht' (w : List Bool) : OpenSlot.read true (pencil w * OpenSlot.vec true) = link w := OpenSlot.overlap_link w
  simp only [read_smul,ht',eval_mul,link_one,
    eval_pow,eval_X,one_pow,eval_C,one_mul] at hh
  refine ⟨k,hk,?_⟩
  rw [phase,phase,OpenSlot.rightSide,OpenSlot.rightSide,mul_smul,hv,← mul_smul]
  congr 1
  rw [hh,map_mul]
  ring

end
end Burau4.Compass.Pivot
