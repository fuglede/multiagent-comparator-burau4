import Proofs.CompassRayJet

/-! At periods divisible by six even the sign is preserved.
The scalar test then gives a congruence on the trace. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

theorem modulus_even (k : ℕ) : modulus (2*k) = X^(6*k)-1 := by
  rw [modulus,tripleScale,pow_mul,neg_sq,← pow_mul,← pow_mul,← Nat.mul_assoc]

theorem even_run (d : Bool) (k : ℕ) :
    Congr (2*k) (pencil (List.replicate (6*k) d)) 1 := by
  cases d
  · have hi : disc • (1 : PM) = qPlane + qLine := by simp [qPlane]
    exact ⟨qLine,by rw [smul_sub,q_sixes,hi,add_sub_add_left_eq_sub,modulus_even,
      sub_smul,one_smul,scale6]⟩
  · have hi : disc • (1 : PM) = projector + planePart := by simp [planePart]
    refine ⟨planePart,?_⟩
    change disc • (pencil (extra k)-1) = _
    rw [smul_sub,split_power,hi,add_sub_add_left_eq_sub,modulus_even,sub_smul,one_smul,scale6]

theorem even_common (l : List Cmd) (k : ℕ) :
    Congr (2*k) (pencil (word k l)) (pencil (word 0 l)) := by
  induction l with
  | nil => exact Congr.refl _ _
  | cons c l ih =>
    cases c with
    | fixed d =>
      rw [word,word,pencil_cons,pencil_cons]
      exact (Congr.refl _ _).mul ih
    | grow d m =>
      have hd : modulus (2*k) ∣ modulus (2*(k*m)) :=
        dvd_pow_sub_one_of_dvd (by rw [← mul_assoc]; exact dvd_mul_right _ _)
      obtain ⟨r,hr⟩ := hd
      obtain ⟨T,ht⟩ := even_run d (k*m)
      have hh : Congr (2*k) (pencil (List.replicate (6*(k*m)) d)) 1 :=
        ⟨r • T,by rw [ht,hr,mul_smul]⟩
      rw [word,word,pencil_append]
      simpa only [one_mul,zero_mul,mul_zero,List.replicate_zero,List.nil_append] using hh.mul ih

theorem trace_period {l : List Cmd} {k : ℕ} (h : Square (word k l)) (ho : (word k l).length % 2 = 1) :
    (X^(6*k)-1) ∣ disc * (X^high (word k l) - (pencil (word 0 l)).trace) := by
  obtain ⟨T,ht⟩ := even_common l k
  have he := congrArg Matrix.trace ht
  rw [Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,Matrix.trace_sub,
    modulus_even,(trace_iff h.closed ho).mpr h.eq] at he
  exact ⟨_,he⟩

theorem trace_degree (w : List Bool) : (pencil w).trace.natDegree ≤ w.length := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => pencil_degree w i i

theorem power_residue (n s : ℕ) : (X^s - 1 : ℤ[X]) ∣ X^n - X^(n%s) := by
  have hd : (X^s - 1 : ℤ[X]) ∣ X^(s*(n/s))-1 :=
    dvd_pow_sub_one_of_dvd (dvd_mul_right _ _)
  have he := dvd_mul_of_dvd_left hd (X^(n%s))
  rwa [sub_mul,one_mul,← pow_add,Nat.div_add_mod] at he

end
end Burau4.Compass.Ray
