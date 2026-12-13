import Proofs.CompassLinePhase

/-! Two homogeneous quadratic functions of a column. Under a run,
one picks up X² at each step and the other stays constant. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def off (d : Bool) (A : PM) : PM := (disc • (1 : PM) - axis d) * A

def size (d : Bool) (A : PM) : ℤ[X] :=
  let Z := off d A
  ((if d then 1 else X) * Z 0 0)^2 + (Z 1 0)^2 + (X * Z 2 0)^2

def rising (d : Bool) (A : PM) := if d then size d A else read d A ^ 2
def fixed (d : Bool) (A : PM) := if d then read d A ^ 2 else size d A

theorem read_step (d : Bool) (A : PM) :
    read d (step X d * A) = (if d then -1 else -X) * read d A := by
  cases d <;> simp [read,step,Matrix.vecMul,dotProduct,Fin.sum_univ_three] <;> ring

theorem off_step (d : Bool) (A : PM) :
    off d (step X d * A) = step X d * off d A := by
  have he : axis d * step X d = step X d * axis d := by
    cases d
    · simp [axis,qLine,jump,step]
      (repeat' apply And.intro) <;> ring
    · exact proj_left.trans proj_right.symm
  simp only [off,sub_mul,smul_mul_assoc,one_mul,mul_sub,mul_smul_comm,← mul_assoc,he]

theorem off_read (d : Bool) (A : PM) : read d (off d A) = 0 := by
  rw [off,sub_mul,smul_mul_assoc,one_mul]
  cases d <;> simp [read,axis,disc,projector,qLine,jump,Fin.sum_univ_three,
    Matrix.vecMul,dotProduct] <;> ring

theorem size_step (d : Bool) (A : PM) :
    size d (step X d * A) = (if d then X^2 else 1) * size d A := by
  have he := off_read d A
  simp only [size,off_step]
  generalize off d A = Z at *
  cases d
  · have hh : Z 1 0 = -X*(Z 0 0 + Z 2 0) := by
      simp only [read,Bool.false_eq_true,ite_false] at he
      linear_combination he
    simp [step,Matrix.vecMul,dotProduct,Fin.sum_univ_three,hh]
    ring
  · have hh : Z 0 0 = -Z 1 0 - X*Z 2 0 := by
      simp only [read,ite_true] at he
      linear_combination he
    simp [step,Matrix.vecMul,dotProduct,Fin.sum_univ_three,hh]
    ring

theorem ratio_smul (d : Bool) (x : ℤ[X]) (A : PM) :
    rising d (x • A) = x^2 * rising d A ∧ fixed d (x • A) = x^2 * fixed d A := by
  cases d <;> simp [rising,fixed,size,off,read] <;> constructor <;> ring

theorem ratio_step (d : Bool) (A : PM) :
    rising d (step X d * A) = X^2 * rising d A ∧ fixed d (step X d * A) = fixed d A := by
  cases d <;> simp [rising,fixed,read_step,size_step,mul_pow]

theorem ratio_run (d : Bool) (A : PM) (n : ℕ) :
    rising d (pencil (List.replicate n d) * A) = X^(2*n) * rising d A ∧
    fixed d (pencil (List.replicate n d) * A) = fixed d A := by
  induction n with
  | zero => simp [pencil]
  | succ n ih =>
    rw [List.replicate_succ,pencil_cons,mul_assoc,(ratio_step _ _).1,(ratio_step _ _).2,
      ih.1,ih.2,Nat.mul_succ,add_comm (2*n) 2,pow_add,mul_assoc]
    exact ⟨rfl,rfl⟩


theorem size_zero {d : Bool} {A : PM} (h : size d A = 0) : ∀ i, off d A i 0 = 0 := by
  let f : ℤ[X] := (if d then 1 else X) * off d A 0 0
  let g := off d A 1 0
  let p := X * off d A 2 0
  change f^2 + g^2 + p^2 = 0 at h
  have hh (t : ℤ) : eval t f = 0 ∧ eval t g = 0 ∧ eval t p = 0 := by
    have he := congrArg (eval t) h
    simp only [eval_add,eval_pow,eval_zero] at he
    exact ⟨by nlinarith [sq_nonneg (eval t g),sq_nonneg (eval t p)],
      by nlinarith [sq_nonneg (eval t f),sq_nonneg (eval t p)],
      by nlinarith [sq_nonneg (eval t f),sq_nonneg (eval t g)]⟩
  have hf : f = 0 := Polynomial.funext (fun t => (hh t).1.trans eval_zero.symm)
  have hg : g = 0 := Polynomial.funext (fun t => (hh t).2.1.trans eval_zero.symm)
  have hp : p = 0 := Polynomial.funext (fun t => (hh t).2.2.trans eval_zero.symm)
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hf).resolve_left (by cases d <;> simp)
  · exact hg
  · exact (mul_eq_zero.mp hp).resolve_left X_ne_zero

end
end Burau4.Compass.OpenSlot
