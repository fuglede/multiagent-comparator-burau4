import Proofs.CompassCongruent

/-! A slot can stand for any multiple of 3k. Signs from the
P slots disappear upon squaring. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

def shortWord (k : ℕ) : List Cmd → List Bool
  | [] => []
  | .fixed d :: l => d :: shortWord k l
  | .grow d m :: l => List.replicate (3*(k*m)) d ++ shortWord k l

theorem short_even (k : ℕ) (l : List Cmd) : shortWord (2*k) l = word k l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c with
    | fixed d => rw [word,shortWord,ih]
    | grow d m => rw [word,shortWord,ih,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]

theorem short_zero (l : List Cmd) : shortWord 0 l = word 0 l := short_even 0 l

theorem sign_sq (k : ℕ) : ((-1 : ℤ[X])^k)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; simp

theorem signed_p_run (k : ℕ) :
    UpToSign k (pencil (List.replicate (3*k) true)) 1 := by
  let s := (-1 : ℤ[X])^k
  have he : disc • pencil (List.replicate (3*k) true) =
      s • (projector + tripleScale k • planePart) := by
    rw [← p_triples,← mul_smul,show s = (-1 : ℤ[X])^k from rfl,← mul_assoc,← pow_two,sign_sq,one_mul]
  refine ⟨s,sign_sq k,s • planePart,?_⟩
  rw [smul_sub,he,smul_comm disc s,← smul_sub,smul_comm (modulus k) s]
  congr 1
  have hi : disc • (1 : PM) = projector + planePart := by simp [planePart]
  rw [hi,add_sub_add_left_eq_sub,modulus,sub_smul,one_smul]

theorem signed_q_run (k : ℕ) :
    UpToSign k (pencil (List.replicate (3*k) false)) 1 := by
  refine ⟨1,one_pow _,qLine,?_⟩
  rw [one_smul,smul_sub,q_triples]
  have hi : disc • (1 : PM) = qPlane + qLine := by simp [qPlane]
  rw [hi,add_sub_add_left_eq_sub,modulus,sub_smul,one_smul]

theorem multiple (k m : ℕ) (d : Bool) :
    UpToSign k (pencil (List.replicate (3*(k*m)) d)) 1 := by
  have h : UpToSign (k*m) (pencil (List.replicate (3*(k*m)) d)) 1 := by
    cases d
    · exact signed_q_run _
    · exact signed_p_run _
  obtain ⟨s,hs,T,he⟩ := h
  have hd : modulus k ∣ modulus (k*m) := dvd_pow_sub_one_of_dvd (dvd_mul_right _ _)
  obtain ⟨r,hr⟩ := hd
  exact ⟨s,hs,r • T,by rw [he,hr,mul_smul]⟩

theorem common (l : List Cmd) (k : ℕ) :
    UpToSign k (pencil (shortWord k l)) (pencil (word 0 l)) := by
  induction l with
  | nil => exact UpToSign.refl _ _
  | cons c l ih =>
    cases c with
    | fixed d =>
      rw [shortWord,word,pencil_cons,pencil_cons]
      exact (UpToSign.refl _ _).mul ih
    | grow d m =>
      rw [shortWord,word,pencil_append]
      simpa only [one_mul,zero_mul,mul_zero,List.replicate_zero,List.nil_append] using
        (multiple k m d).mul ih

end
end Burau4.Compass.Ray
