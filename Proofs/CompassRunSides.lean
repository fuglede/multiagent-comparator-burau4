import Proofs.CompassRunRatio

/-! The line component of the suffix never vanishes. A vanishing
plane component lets us drop the entire run. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def rightSide (r : List Bool) := pencil r * vec true

def leftSide (l : List Bool) := (pencil l).adjugate * vec true

theorem read_right (r : List Bool) (d : Bool) : read d (rightSide r) ≠ 0 := by
  have hh : Signed (mark (pencil r * projector)) := by
    induction r with
    | nil =>
      rw [show pencil [] = 1 from rfl,one_mul,mark_proj]
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    | cons b r ih => rw [pencil_cons,mul_assoc,map_mul,mark_step]; exact ih.left b
  have he (i : Fin 3) : eval (-1) (rightSide r i 0) = 1 ∨ eval (-1) (rightSide r i 0) = -1 := by
    have hc : rightSide r i 0 = (pencil r * projector) i 0 := by
      simp [rightSide,vec,Matrix.mul_apply,Fin.sum_univ_three,projector]
    rw [hc]
    exact sq_eq_one_iff.mp (hh i 0)
  intro h
  have hz := congrArg (eval (-1 : ℤ)) h
  have := he 0
  have := he 1
  have := he 2
  cases d <;> simp [read] at hz <;> omega

theorem right_pick (r : List Bool) : rightSide r * pick = rightSide r := by
  rw [rightSide,mul_assoc]
  simp [vec,pick]

variable {r l : List Bool} {d : Bool} {n : ℕ}

theorem right_axis (hs : size d (rightSide r) = 0) :
    disc • rightSide r = read d (rightSide r) • vec d := by
  have hz : off d (rightSide r) = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · exact size_zero hs i
    · simp [off,rightSide,vec,Matrix.mul_apply,Fin.sum_univ_three]
    · simp [off,rightSide,vec,Matrix.mul_apply,Fin.sum_univ_three]
  rw [off,sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at hz
  rw [hz,← axis_pick,right_pick]

def run (l : List Bool) (d : Bool) (n : ℕ) (r : List Bool) :=
  l ++ (List.replicate n d ++ r)

theorem vec_pow (d : Bool) (n : ℕ) :
    pencil (List.replicate n d) * vec d = ((if d then -1 else -X : ℤ[X])^n) • vec d := by
  have he : step X d * vec d = (if d then -1 else -X : ℤ[X]) • vec d := by
    apply Matrix.ext
    intro i j
    cases d <;> fin_cases i <;> fin_cases j <;>
      simp [vec,step,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  induction n with
  | zero => simp [pencil]
  | succ n ih =>
    rw [List.replicate_succ,pencil_cons,mul_assoc,ih,mul_smul_comm,he,← mul_smul,pow_succ]

theorem drop_run (h : Carries (run l d n r) true) (hs : size d (rightSide r) = 0) :
    Carries (l++r) true := by
  have he : pencil (List.replicate n d) * rightSide r =
      ((if d then -1 else -X : ℤ[X])^n) • rightSide r := by
    apply smul_right_injective PM disc_ne
    dsimp only
    rw [← mul_smul_comm,smul_comm disc,right_axis hs,mul_smul_comm,vec_pow,smul_comm]
  have hn : (if d then -1 else -X : ℤ[X])^n ≠ 0 := pow_ne_zero _ (by cases d <;> simp)
  rw [Carries,run,pencil_append,pencil_append,mul_assoc (pencil l),mul_assoc,
    ← rightSide,he,mul_smul_comm,mul_smul_comm] at h
  rw [Carries,pencil_append,mul_assoc]
  exact (smul_eq_zero.mp h).resolve_left hn

end
end Burau4.Compass.OpenSlot
