import Proofs.CompassRayScalar

/-! A common polynomial divisor for all run deletions. The
denominator D occurs once, irrespective of how many runs move. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

def modulus (k : ℕ) := tripleScale k - 1

def Congr (k : ℕ) (A B : PM) :=
  ∃ T : PM, disc • (A-B) = modulus k • T

def UpToSign (k : ℕ) (A B : PM) :=
  ∃ s : ℤ[X], s^2 = 1 ∧ Congr k A (s • B)

variable {A B C E : PM} {k : ℕ}

theorem Congr.refl (k : ℕ) (A : PM) : Congr k A A := ⟨0,by simp⟩

theorem Congr.mul (h : Congr k A B) (g : Congr k C E) : Congr k (A*C) (B*E) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨S,hs⟩ := g
  refine ⟨T*C+B*S,?_⟩
  have he : A*C-B*E = (A-B)*C+B*(C-E) := by rw [sub_mul,mul_sub]; abel
  rw [he,smul_add,← smul_mul_assoc,← mul_smul_comm,ht,hs,smul_mul_assoc,mul_smul_comm,smul_add]

theorem UpToSign.refl (k : ℕ) (A : PM) : UpToSign k A A :=
  ⟨1,one_pow _,by rw [one_smul]; exact Congr.refl _ _⟩

theorem UpToSign.mul (h : UpToSign k A B) (g : UpToSign k C E) :
    UpToSign k (A*C) (B*E) := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,g⟩ := g
  refine ⟨s*t,by rw [mul_pow,hs,ht,mul_one],?_⟩
  have he := Congr.mul h g
  rw [smul_mul_assoc,mul_smul_comm,← mul_smul] at he
  exact he

theorem UpToSign.square (h : UpToSign k A B) : Congr k (A^2) (B^2) := by
  obtain ⟨s,hs,h⟩ := h
  have he := h.mul h
  rwa [smul_mul_assoc,mul_smul_comm,← mul_smul,← pow_two s,hs,one_smul,← pow_two,← pow_two] at he

theorem modulus_degree (hk : 0 < k) : (modulus k).natDegree = 3*k := by
  have hh : (tripleScale k).natDegree = 3*k := by
    rw [tripleScale,natDegree_pow,natDegree_neg,natDegree_X_pow,mul_comm]
  rw [modulus,natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,hh]; omega),hh]

theorem low_multiple {p : ℤ[X]} (hd : modulus k ∣ disc*p)
    (hw : p.natDegree + 2 < 3*k) : p = 0 := by
  by_contra hn
  have he := natDegree_le_of_dvd hd (mul_ne_zero disc_ne hn)
  have hc : disc.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (by simp)) (by simp))
  rw [modulus_degree (by omega),natDegree_mul disc_ne hn] at he
  omega

theorem Congr.entry (h : Congr k A B) (i j : Fin 3) : modulus k ∣ disc * (A i j - B i j) := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T i j,congrArg (fun M => M i j) ht⟩

end
end Burau4.Compass.Ray
