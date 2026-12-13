import Proofs.CompassTrace
import Proofs.CompassDefect

/-! A cyclic run can be no longer than the order of the single
matrix coefficient obtained by deleting that run. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem proj_trace (B : PM) :
    (projector * B).trace = (projector * B * projector) 0 0 := by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,projector,Matrix.vecMul,dotProduct]
  ring

theorem trace_gap {r : List Bool} (hr : r ≠ []) (n : ℕ) :
    X^n ∣ disc * (pencil (List.replicate n true ++ r)).trace -
      (-1)^n * bridge false false r := by
  have hx (i : Fin 3) : X ∣ pencil r 1 i := by
    cases r with
    | nil => contradiction
    | cons d r =>
      rw [pencil_cons]
      cases d <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three]
  have he : X^n ∣ (disc • (step (X : ℤ[X]) true ^ n * pencil r) -
      ((-1 : ℤ[X]) ^ n) • (projector * pencil r)).trace :=
    Finset.dvd_sum fun i _ => divided_error _ _ _ (hx i) n
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,proj_trace] at he
  rw [pencil_append,show pencil (List.replicate n true) = step X true ^ n by simp [pencil]]
  exact he

theorem low_link_le (r : List Bool) (hr : r ≠ []) : low false false r ≤ r.length + 1 := by
  cases r with
  | nil => contradiction
  | cons d r =>
    cases d
    · have hq : (projector * step (X : ℤ[X]) false) 0 = ![-1,-1,-1] := by
        funext i
        fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_three,projector,step]
      have hh (i : Fin 3) : ((projector * step (X : ℤ[X]) false * pencil r) 0 i).natDegree ≤ r.length := by
        rw [Matrix.mul_apply]
        apply natDegree_sum_le_of_forall_le
        intro j _
        rw [hq]
        fin_cases j <;> simp [pencil_degree]
      apply le_trans (natTrailingDegree_le_natDegree _)
      simp only [bridge,show edge false = projector from rfl,pencil_cons,← mul_assoc,List.length_cons]
      rw [Matrix.mul_apply]
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply le_trans natDegree_mul_le
      have he : (projector i 0).natDegree ≤ 1 := by fin_cases i <;> simp [projector]
      have := hh i
      omega
    · rw [low,bridge_left,natTrailingDegree_neg,List.length_cons]
      exact low_size _ _ _

theorem Square.p_gap {n : ℕ} {r : List Bool}
    (h : Square (List.replicate n true ++ r))
    (ho : (List.replicate n true ++ r).length % 2 = 1) :
    n ≤ low false false r := by
  have hr : r ≠ [] := by
    have := h.defect.has_false
    intro e
    simp [e] at this
  have he := trace_gap hr n
  rw [(trace_iff h.closed ho).mpr h.eq] at he
  let k := min n (high (List.replicate n true ++ r))
  have hd := dvd_trans (pow_dvd_pow X (show k ≤ n from min_le_left _ _)) he
  have hm := (dvd_sub_right (dvd_mul_of_dvd_right
    (pow_dvd_pow X (show k ≤ high (List.replicate n true ++ r) from min_le_right _ _)) disc)).mp hd
  have hh : X^k ∣ bridge false false r := by
    have hh : X^k ∣ (-1)^n * ((-1)^n * bridge false false r) := dvd_mul_of_dvd_right hm _
    rwa [← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at hh
  have hf : k ≤ low false false r :=
    le_natTrailingDegree (bridge_left_ne _ _) (X_pow_dvd_iff.mp hh)
  have hc := h.closed
  have ht := low_link_le r hr
  simp [k,high,Closed] at hf hc
  omega

end
end Burau4.Compass
