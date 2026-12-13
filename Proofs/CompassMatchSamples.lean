import Proofs.CompassMatchBalance

/-! Sample the normalized vectors at the two signs and the two fourth roots. The tests work in either direction. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

open LaurentPolynomial

theorem unpull (w : List Bool) : pencil w * pull w = lift (w.length+1) 1 := by
  have he := pull_spec w
  have hc : (pencil w * pull w) * pencil w = lift (w.length+1) 1 * pencil w := by
    rw [mul_assoc,he,left_lift,right_lift,mul_one,one_mul]
  have hh := congrArg (fun A => A * (pencil w).adjugate) hc
  change _ * (pencil w).adjugate = _ * (pencil w).adjugate at hh
  rw [mul_assoc _ (pencil w) _,mul_assoc (lift _ _) (pencil w) _,mul_adjugate,
    mul_smul_comm,mul_one,mul_smul_comm,mul_one] at hh
  exact smul_right_injective PM (det_ne w) hh


theorem sample_int {f : R →+* ℤ} {s : ℤ} (ha : f u = s) (hb : f z = s) (p : ℤ[X]) :
    f (rating p) = (eval s p)^2 := by
  have he : f.comp incl = evalRingHom s := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [incl_X,ha]
  have hg : (f.comp invert.toRingHom).comp incl = evalRingHom s := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [incl_X,show invert u = z by simp [u,z,t],hb]
  rw [rating,LaurentNorm.scalar,map_mul,pow_two]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun he p) (DFunLike.congr_fun hg p)

def signs (A : PM) :=
  (eval 1 (OpenSlot.read true A))^2 = 1 ∧ ∀ i, (eval (-1) (A i 0))^2 = 1

theorem signs_seed (d : Bool) : signs (OpenSlot.vec d) := by
  constructor
  · cases d <;> norm_num [OpenSlot.vec,OpenSlot.read]
  · intro i; cases d <;> fin_cases i <;> norm_num [OpenSlot.vec]

theorem signs_step (d : Bool) (A : PM) : signs (step X d * A) ↔ signs A := by
  have he : eval (1 : ℤ) (OpenSlot.read true (step X d * A)) =
      -eval 1 (OpenSlot.read true A) := by
    cases d <;> simp [OpenSlot.read,step,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  rw [signs,he,neg_sq,signs]
  apply and_congr_right
  intro _
  have hf (p : Fin 3 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
    ⟨fun h => ⟨h _,h _,h _⟩,fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2⟩
  rw [hf,hf]
  cases d <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three,and_comm,and_left_comm,and_assoc]


theorem signs_word (w : List Bool) (A : PM) : signs (pencil w * A) ↔ signs A := by
  induction w with
  | nil => simp [pencil]
  | cons d w ih => rw [pencil_cons,mul_assoc,signs_step,ih]

theorem signs_pull (w : List Bool) (d : Bool) : signs (pull w * OpenSlot.vec d) := by
  rw [← signs_word w,← mul_assoc,unpull,right_lift,one_mul]
  obtain ⟨hl,hr⟩ := signs_seed d
  constructor
  · simpa [lift,OpenSlot.read] using hl
  · intro i
    simp [lift,mul_pow,← pow_right_comm (-1 : ℤ) 2,hr]

theorem signs_good {A : PM} (h : signs A) (d : Bool)
    (hi : fourth (rating (OpenSlot.read d A)) = 1) : Good (rating (OpenSlot.read d A)) := by
  refine ⟨rating_symm _,?_,?_,hi⟩
  · rw [sample_int value_u.1 value_z.1]
    cases d <;> simpa [OpenSlot.read] using h.1
  · rw [sample_int value_u.2.1 value_z.2.1]
    have ha := sq_eq_one_iff.mp (h.2 0)
    have hb := sq_eq_one_iff.mp (h.2 1)
    have hc := sq_eq_one_iff.mp (h.2 2)
    cases d <;> simp only [OpenSlot.read,eval_add,eval_mul,eval_X,Bool.false_eq_true,↓reduceIte]
    all_goals rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
      norm_num [ha,hb,hc]
end
end Burau4.Compass.Match
