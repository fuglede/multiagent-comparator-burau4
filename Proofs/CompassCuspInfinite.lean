import Proofs.CompassCuspExample

/-! Even P to powers divisible by six gives infinitely many labels for the Q line. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

theorem Orbit.pow {v : V} (h : Orbit v) (d : Bool) (n : ℕ) :
    Orbit ((step s d ^ n) *ᵥ v) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ',← mulVec_mulVec]; exact ih.turn d

theorem nilp_pow (v : V) (d : Bool) (n : ℕ) :
    nilp ((step s d ^ n) *ᵥ v) * step s d ^ n = step s d ^ n * nilp v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec,nilp_step,mul_assoc,(show
        invStep d * (step s d * step s d ^ n) = step s d ^ n by
      rw [← mul_assoc,(inverse d).2,one_mul]),mul_assoc,ih,mul_assoc]

def orbitQ (k : ℕ) : Axis :=
  ⟨step s true ^ (6*k) *ᵥ col false,1,(Orbit.start false).pow _ _⟩

theorem orbitQ_eq (k : ℕ) :
    (orbitQ k).label * nilp (col true) = nilp (col false) * nilp (col true) +
    (k : E) • ((2*(1+s)) • (nilp (col true) * nilp (col false) * nilp (col true))) := by
  have he : step s true ^ (6*k) * nilp (col true) = nilp (col true) := by
    rw [scalar_step,add_mul,one_mul,smul_mul_assoc,(Orbit.start true).square,smul_zero,add_zero]
  have hh := congrArg (· * nilp (col true)) (nilp_pow (col false) true (6*k))
  rw [mul_assoc,he,scalar_step,add_mul,one_mul,add_mul,smul_mul_assoc,smul_mul_assoc] at hh
  rw [← mul_smul,mul_comm (k : E)]
  simpa only [orbitQ,Axis.label,scalar_step,ite_true,one_mul] using hh

theorem orbitQ_injective : Function.Injective (fun k : ℕ => (orbitQ k).label) := by
  intro i j h
  change (orbitQ i).label = (orbitQ j).label at h
  have he := orbitQ_eq i
  rw [h,orbitQ_eq,add_right_inj] at he
  let B := (2*(1+s)) • (nilp (col true) * nilp (col false) * nilp (col true))
  have hb : B ≠ 0 := by decide +kernel
  exact Nat.cast_injective (R := E) ((smul_left_injective E hb) he.symm)

theorem infinite_labels : (Set.range Axis.label).Infinite := by
  apply (Set.infinite_range_of_injective orbitQ_injective).mono
  rintro _ ⟨k,rfl⟩
  exact ⟨orbitQ k,rfl⟩

end
end Burau4.Compass.Cusp
