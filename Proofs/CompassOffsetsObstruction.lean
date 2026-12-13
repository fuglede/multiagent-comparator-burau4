import Proofs.CompassOffsetsStairs

/-! A potential kernel element in any Nielsen basis cannot be cut into two passing strings and a single extra power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Nielsen
variable {v w : List (ℤ × ℤ)} {i j k l : ℤ} {s : EndsAt}

def apart (i : ℤ) : List (ℤ × ℤ) → Prop
  | [] => True
  | (j,_)::_ => i≠j

theorem candidate (a : passes v) (e : apart i v) : Resolve.Candidate i (spell v) := by
  cases v with
  | nil => exact .inl (.inl rfl)
  | cons p v =>
    obtain ⟨j,l⟩ := p
    have r := head a
    change i≠j at e
    by_cases h : |i-j|=1
    · exact .inr ⟨_,_,r,h⟩
    rw [abs_eq_max_neg] at h
    exact .inl (.inr ⟨_,_,r.recognize,by rw [abs_eq_max_neg]; omega⟩)

theorem one_power {m n : ℤ} (a : passes v) (b : passes w) (r : apart i v) (s : apart i w)
    (e : rho (foldFree (generator i k*spell v*crossGen^m)) =
      rho (foldFree (spell w*crossGen^n))) : k=0 ∧ v=w ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  have z : k=0 := by
    by_contra x
    exact (candidate a r).isolate (candidate b s) x t
  exact ⟨z,unique a b (by simpa [z,generator] using e)⟩

def hit (x : F2) :=
  ∃ (i k n : ℤ) (v w : List (ℤ × ℤ)), passes v ∧ passes w ∧ apart i v ∧ apart i w ∧
    x=generator i k*spell v*crossGen^n*(spell w)⁻¹

theorem hit_trivial {x : F2} (h : hit x) (t : rho (foldFree x)=1) : x=1 := by
  obtain ⟨i,k,n,v,w,a,b,r,s,rfl⟩ := h
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at t
  obtain ⟨rfl,rfl,rfl⟩ := one_power (i:=i) (k:=k) (m:=n) (n:=0) a b r s (by simpa using t)
  simp [generator]

theorem obstruction {x : F2} (u : x≠1) (t : rho (foldFree x)=1)
    (moves : List Move) (g : F2) : ¬hit (g⁻¹*reword moves x*g) := by
  intro h
  have r := hit_trivial h (by
    simp only [map_mul,map_inv,(reword_ker moves x).mpr t,mul_one,inv_mul_cancel])
  exact ThreeCover.reword_ne_one moves u
    (by simpa [mul_assoc] using congrArg (fun y => g*y*g⁻¹) r)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
