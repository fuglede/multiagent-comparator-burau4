import Proofs.CompassCrossTrace

/-! The three orders of the quadratic terms must attain their
minimum at least twice. This gives at most two admissible exponents,
with zero as representative for the identically zero equation. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def crossOptions (A B H : ℤ[X]) : Finset ℕ :=
  let a := A.natTrailingDegree
  let b := B.natTrailingDegree
  let h := H.natTrailingDegree
  if A = 0 then
    if B = 0 then {0} else {(b-h)/3}
  else if B = 0 then {(h-a)/3}
  else if H = 0 ∨ a+b ≤ 2*h then {(b-a)/6}
  else {(h-a)/3,(b-h)/3}

theorem cross_size (A B H : ℤ[X]) : (crossOptions A B H).card ≤ 2 := by
  have hp (u v : ℕ) : (Finset.card {u,v}) ≤ 2 :=
    (Finset.card_insert_le u {v}).trans (by simp)
  unfold crossOptions
  dsimp only
  split_ifs <;> first | apply hp | simp

theorem triple_low (k : ℕ) :
    (tripleScale k).natTrailingDegree = 3*k := by
  rw [tripleScale,neg_pow,← pow_mul,natTrailingDegree_mul (pow_ne_zero _ (by simp))
    (pow_ne_zero _ X_ne_zero),natTrailingDegree_X_pow]
  simp [coeff_zero_eq_eval_zero]

theorem triple_inj : Function.Injective tripleScale := by
  intro i j h
  have he := congrArg natTrailingDegree h
  rw [triple_low,triple_low] at he
  omega

variable {A B H : ℤ[X]} {k : ℕ}

theorem Root.choices (he : Root A B H k) :
    k ∈ crossOptions A B H ∨ (0 < k ∧ Root A B H 0) := by
  have hn := tripleScale_ne k
  unfold Root at he
  unfold crossOptions
  dsimp only
  by_cases ha : A = 0
  · rw [ite_eq_left ha,ha]
    rw [ha,zero_mul,zero_add] at he
    by_cases hb : B = 0
    · rw [ite_eq_left hb]
      rw [hb] at he
      have hh := (mul_eq_zero.mp he.symm).resolve_right hn
      rcases Nat.eq_zero_or_pos k with h|h
      · exact .inl (by simp [h])
      · exact .inr ⟨h,by simp [Root,hb,hh]⟩
    · left
      have hh : H ≠ 0 := left_ne_zero_of_mul (he ▸ hb : H * tripleScale k ≠ 0)
      rw [ite_eq_right hb,Finset.mem_singleton,he,natTrailingDegree_mul hh hn,triple_low]
      omega
  left
  rw [ite_eq_right ha]
  by_cases hb : B = 0
  · rw [hb,add_zero,pow_two,← mul_assoc] at he
    have hh := mul_right_cancel₀ hn he
    rw [ite_eq_left hb,Finset.mem_singleton,← hh,natTrailingDegree_mul ha hn,triple_low]
    omega
  rw [ite_eq_right hb]
  have hx := mul_ne_zero ha (pow_ne_zero 2 hn)
  have hk : (A * tripleScale k ^ 2).natTrailingDegree = A.natTrailingDegree + 6*k := by
    rw [natTrailingDegree_mul ha (pow_ne_zero _ hn),pow_two,natTrailingDegree_mul hn hn,triple_low]
    omega
  rcases lt_trichotomy (A * tripleScale k ^ 2).natTrailingDegree B.natTrailingDegree with ht|ht|ht
  · obtain ⟨hz,hl⟩ := low_add _ _ hx ht
    rw [he] at hz hl
    have hh := left_ne_zero_of_mul hz
    rw [natTrailingDegree_mul hh hn,triple_low] at hl
    rw [ite_eq_right (not_or.mpr ⟨hh,by omega⟩),Finset.mem_insert]
    exact .inl (by omega)
  · split
    · rw [Finset.mem_singleton]; omega
    · rename_i h
      push Not at h
      have hh := le_natTrailingDegree (mul_ne_zero h.1 hn) (n := B.natTrailingDegree) (by
        intro n hn'
        rw [← he,coeff_add,coeff_eq_zero_of_lt_natTrailingDegree (hn'.trans_eq ht.symm),
          coeff_eq_zero_of_lt_natTrailingDegree hn',add_zero])
      rw [natTrailingDegree_mul h.1 hn,triple_low] at hh
      omega
  · obtain ⟨hz,hl⟩ := low_add _ _ hb ht
    rw [add_comm,he] at hz hl
    have hh := left_ne_zero_of_mul hz
    rw [natTrailingDegree_mul hh hn,triple_low] at hl
    rw [ite_eq_right (not_or.mpr ⟨hh,by omega⟩),Finset.mem_insert,Finset.mem_singleton]
    exact .inr (by omega)

end
end Burau4.Compass
