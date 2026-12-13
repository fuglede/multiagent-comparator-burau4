import Proofs.CompassGapSum

/-! Total degree is controlled by length. Only the zeroth row
and column of the boundary matrices are needed. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

private theorem entry_sum (A B : PM) (i j : Fin 3) {m n : ℕ}
    (h : ∀ k, (A i k).natDegree ≤ m) (g : ∀ k, (B k j).natDegree ≤ n) :
    ((A * B) i j).natDegree ≤ m+n := by
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h k) (g k))

theorem pencil_degree (l : List Bool) (i j : Fin 3) : (pencil l i j).natDegree ≤ l.length := by
  have he (i : Fin 3) (d : Bool) (k : Fin 3) : (step (X : ℤ[X]) d i k).natDegree ≤ 1 := by
    have hh : (-1-X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    cases d <;> fin_cases i <;> fin_cases k <;> simp [step,hh]
  induction l generalizing i with
  | nil => by_cases h : i = j <;> simp [pencil,h]
  | cons d l ih =>
    rw [List.length_cons,add_comm,pencil_cons]
    exact entry_sum _ _ _ _ (he i d) ih

theorem bridge_degree (a b : Bool) (l : List Bool) :
    (bridge a b l).natDegree ≤ l.length + 2 := by
  have hr (k : Fin 3) : (edge a 0 k).natDegree ≤ 1 := by
    cases a <;> fin_cases k <;> simp [edge,projector,Matrix.one_apply]
  have hc (k : Fin 3) : (edge b k 0).natDegree ≤ 1 := by
    cases b <;> fin_cases k <;> simp [edge,projector,Matrix.one_apply]
  rw [show l.length+2 = 1+l.length+1 by omega,bridge]
  exact entry_sum _ _ _ _ (fun k => entry_sum _ _ _ _ hr (fun i => pencil_degree l i k)) hc

theorem low_size (a b : Bool) (l : List Bool) :
    low a b l ≤ l.length + 2 := le_trans (natTrailingDegree_le_natDegree _) (bridge_degree a b l)

end
end Burau4.Compass
