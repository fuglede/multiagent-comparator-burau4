import Proofs.CompassMinimalLine

/-! The maximum degree in coordinates (f,b,Xc) is nondecreasing
under both steps. A return with phase a ends at height a+2. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def Below (n : ℕ) (A : PM) : Prop :=
  (A 0 0).natDegree ≤ n ∧ (A 1 0).natDegree ≤ n ∧ (X * A 2 0).natDegree ≤ n

theorem lower_X {p : ℤ[X]} {n : ℕ} (h : (X*p).natDegree ≤ n) : p.natDegree ≤ n := by
  by_cases hp : p = 0
  · simp [hp]
  rw [natDegree_X_mul hp] at h
  omega

private theorem lost_entry {x y t : ℤ[X]} {n : ℕ}
    (h : ((-1-X)*x + (-1-X)*y - t).natDegree ≤ n)
    (hx : (X*x).natDegree ≤ n) (hy : (X*y).natDegree ≤ n) : t.natDegree ≤ n := by
  have ha := natDegree_add_le_of_degree_le (lower_X hx) (lower_X hy)
  have hb := natDegree_add_le_of_degree_le hx hy
  have hc := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ha hb) h
  rwa [show x+y+(X*x+X*y)+((-1-X)*x+(-1-X)*y-t) = -t by ring,natDegree_neg] at hc

theorem Below.step_back {n : ℕ} {A : PM} {d : Bool} (h : Below n (step X d * A)) :
    Below n A := by
  cases d
  · simp [Below,step,Matrix.vecMul,dotProduct,Fin.sum_univ_three] at h
    refine ⟨lower_X h.2.2, lost_entry ?_ h.2.2 h.2.1,h.2.1⟩
    convert h.1 using 2
    ring
  · simp [Below,step,Matrix.vecMul,dotProduct,Fin.sum_univ_three] at h
    refine ⟨lower_X h.2.1,lower_X h.2.2,lost_entry ?_ h.2.1 h.2.2⟩
    convert h.1 using 2
    ring

theorem Below.suffix {n : ℕ} {l r : List Bool} (h : Below n (rightSide (l++r))) :
    Below n (rightSide r) := by
  induction l with
  | nil => exact h
  | cons d l ih =>
    rw [List.cons_append,rightSide,pencil_cons,mul_assoc] at h
    exact ih h.step_back

theorem Carries.right {w : List Bool} {a : ℕ} (h : Carries w true) (hp : link w = phase w a * disc) :
    rightSide w = phase w a • vec true := by
  apply smul_right_injective PM disc_ne
  change disc • (pencil w * vec true) = disc • phase w a • vec true
  rw [h.image,← mul_smul,mul_comm disc,← hp,← overlap_link]
  rfl

theorem Carries.height {w : List Bool} {a : ℕ}
    (h : Carries w true) (hp : link w = phase w a * disc) :
    Below (a+2) (rightSide w) := by
  rw [h.right hp]
  have ht : (phase w a * X).natDegree ≤ a+1 :=
    natDegree_mul_le.trans (by rw [phase_degree,natDegree_X])
  have hg : (X * (phase w a * X)).natDegree ≤ a+2 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  simp only [Below,Matrix.smul_apply,smul_eq_mul,vec]
  change (phase w a * 1).natDegree ≤ _ ∧ (phase w a * -X).natDegree ≤ _ ∧ _
  rw [mul_one,mul_neg,natDegree_neg,phase_degree]
  exact ⟨by omega,by omega,hg⟩

end
end Burau4.Compass.OpenSlot
