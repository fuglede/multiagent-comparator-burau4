import Proofs.CompassWrapLimit

/-! The common-divisor argument for odd squares has the same
two-degree loss as the one for entries. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

variable {l : List Cmd} {k : ℕ}

theorem trace_bound (hw : (word 0 l).length + 2 < 6*k)
    (h : Square (word k l)) (ho : (word k l).length % 2 = 1) :
    (pencil (word 0 l)).trace = X^high (word 0 l) := by
  have hc : Closed (word 0 l) := by
    have := word_mod l k 0
    have := h.closed
    unfold Closed at *
    omega
  have ht := trace_degree (word 0 l)
  have he : (disc * (pencil (word 0 l)).trace).natDegree < 6*k :=
    natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add disc_degree ht) (by omega))
  let n := high (word k l)
  have hd := dvd_sub (trace_period h ho) (dvd_mul_of_dvd_right (power_residue n (6*k)) disc)
  unfold n at hd
  rw [← mul_sub,sub_sub_sub_cancel_left,mul_sub] at hd
  have hn := Nat.mod_lt n (show 0 < 6*k by omega)
  obtain ⟨d,hg⟩ := height_step l k
  have ha : n%(6*k) + 6*k*(n/(6*k)) = high (word 0 l) + 2*k*d :=
    (Nat.mod_add_div n _).trans hg
  change X^(6*k)-1 ∣ disc * X^(n%(6*k)) - disc * (pencil (word 0 l)).trace at hd
  generalize n%(6*k) = a at hd hn ha
  by_cases hu : a+2 < 6*k
  · have hh : (disc*X^a).natDegree < 6*k := by
      apply natDegree_mul_le.trans_lt
      rw [natDegree_X_pow]
      have := disc_degree
      omega
    have hh' := (mul_left_cancel₀ disc_ne (unique_short hh he hd)).symm
    rwa [trace_monomial hc hh'] at hh'
  have hf := wrap_term (by omega) he hd
  have hh := natDegree_mul_le (p := disc) (q := (pencil (word 0 l)).trace)
  have := disc_degree
  rcases show 6*k = a+1 ∨ 6*k = a+2 by omega with h₁|h₂
  · obtain ⟨hb,hl⟩ := hf.1 h₁
    have hp := compare_heights hc (by omega) (by omega) ha
    rw [hp.1 h₁,pure_q _ (by omega)] at hb
    contradiction
  · obtain ⟨hb,hl⟩ := hf.2 h₂
    have hp := compare_heights hc (by omega) (by omega) ha
    rw [hp.2 h₂,pure_p _ (by omega)] at hb
    contradiction

end
end Burau4.Compass.Ray
