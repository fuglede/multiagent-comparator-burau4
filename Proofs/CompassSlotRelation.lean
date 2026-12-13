import Proofs.CompassSlotTransport

/-! The two possible line transports give different relations
between positive words. In the equal-letter case the middle word
must contain a Q to give a genuine relation. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def cube (d : Bool) := List.replicate 3 d

theorem cube_eq (d : Bool) : pencil (cube d) = step X d ^ 3 := by simp [cube,pencil,pow_succ']

variable {m : List Bool}

theorem Carries.slide (h : Carries m true) :
    pencil (cube true ++ m) = pencil (m ++ cube true) := by
  have he : projector * pencil m = pencil m * projector := h.intertwine
  rw [pencil_append,pencil_append,cube_eq,p_cube,sub_mul,mul_sub,scalar,
    smul_mul_assoc,one_mul,mul_smul_comm,mul_one,smul_mul_assoc,mul_smul_comm,he]

theorem Carries.erase (h : Carries m false) :
    pencil (cube true ++ m ++ cube false) = (X^3 : ℤ[X]) • pencil m := by
  have he : projector * pencil m = pencil m * qLine := h.intertwine
  have hg : projector * pencil m * qLine = disc • (pencil m * qLine) := by
    rw [mul_assoc,← he,← mul_assoc,proj_square,smul_mul_assoc]
  have hq : step X false ^ 3 = 1 - (1+X : ℤ[X]) • qLine := by
    simp [q_three,qLine,sub_eq_add_neg]
  rw [pencil_append,pencil_append,cube_eq,cube_eq,p_cube,hq]
  simp only [scalar,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hg]
  rw [he]
  unfold disc
  module

private theorem genuine (m : List Bool) (hq : false ∈ m) : cube true ++ m ≠ m ++ cube true := by
  induction m with
  | nil => simp at hq
  | cons d m ih =>
    cases d
    · intro he; cases he
    · intro he
      exact ih (by simpa using hq) (List.cons.inj he).2

theorem Carries.unfaithful {d : Bool} (h : Carries m d) (hg : d = false ∨ false ∈ m) :
    ¬ Faithful := by
  intro hf
  cases d
  · have hh : cube true ++ m ++ cube false = m :=
      projective hf (a := 1) one_ne_zero ((one_smul _ _).trans h.erase)
    have := congrArg List.length hh
    simp [cube] at this
    omega
  · exact genuine _ (hg.resolve_left (by decide)) (faithful_iff_free_monoid.mp hf h.slide)

theorem carries_scalar {n : ℕ} (h : pencil m = scalar n) : Carries m true := by
  rw [Carries,h,scalar,smul_mul_assoc,one_mul,mul_smul_comm]
  have he : planePart * vec true = 0 := by
    rw [planePart,sub_mul,smul_mul_assoc,one_mul,sub_eq_zero]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [vec,disc,projector] <;> ring
  rw [he,smul_zero]

end
end Burau4.Compass.OpenSlot
