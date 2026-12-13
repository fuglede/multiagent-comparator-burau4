import Proofs.CompassSplitRoots

/-! Solve the valuation constraint on a split without trying every
distribution of its fixed total. At most two indices are needed. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem low_add (a b : ℤ[X]) (ha : a ≠ 0)
    (hlt : a.natTrailingDegree < b.natTrailingDegree) :
    a + b ≠ 0 ∧ (a+b).natTrailingDegree = a.natTrailingDegree := by
  have hh : (a+b).coeff a.natTrailingDegree ≠ 0 := by
    rwa [coeff_add,coeff_eq_zero_of_lt_natTrailingDegree hlt,add_zero,
      coeff_natTrailingDegree_ne_zero]
  have hn : a+b ≠ 0 := by intro e; simp [e] at hh
  refine ⟨hn,le_antisymm (natTrailingDegree_le_of_ne_zero hh) ?_⟩
  apply le_natTrailingDegree hn
  intro i hi
  rw [coeff_add,coeff_eq_zero_of_lt_natTrailingDegree hi,
    coeff_eq_zero_of_lt_natTrailingDegree (hi.trans hlt),add_zero]

theorem low_scale (i : ℕ) {a : ℤ[X]} (ha : a ≠ 0) :
    (scale6 i * a).natTrailingDegree = 6*i + a.natTrailingDegree := by
  rw [natTrailingDegree_mul (scale6_ne _) ha,scale6,natTrailingDegree_X_pow]

/-- For X^(6i) A + X^(6j) B = H and i+j=s, list candidates for i.
When A=B=0 keep only the endpoint s. -/
def choices (A B H : ℤ[X]) (s : ℕ) : Finset ℕ :=
  let a := A.natTrailingDegree
  let b := B.natTrailingDegree
  let h := H.natTrailingDegree
  if A = 0 then
    if B = 0 then {s} else {s - (h-b)/6}
  else if B = 0 then {(h-a)/6}
  else if H = 0 ∨ 6*s+a+b ≤ 2*h then {(6*s+b-a)/12}
  else {(h-a)/6,s - (h-b)/6}

theorem choices_size (A B H : ℤ[X]) (s : ℕ) : (choices A B H s).card ≤ 2 := by
  have hp (u v : ℕ) : (Finset.card {u,v}) ≤ 2 :=
    (Finset.card_insert_le u {v}).trans (by simp)
  unfold choices
  dsimp only
  split_ifs <;> first | apply hp | simp

theorem mem_choices {i j : ℕ} {A B H : ℤ[X]}
    (he : scale6 i * A + scale6 j * B = H) (hn : A ≠ 0 ∨ B ≠ 0) :
    i ∈ choices A B H (i+j) := by
  subst H
  unfold choices
  dsimp only
  by_cases ha : A = 0
  · have hb := hn.resolve_left (not_not.mpr ha)
    rw [ite_eq_left ha,ite_eq_right hb,ha,mul_zero,zero_add,low_scale j hb,Finset.mem_singleton]
    omega
  rw [ite_eq_right ha]
  by_cases hb : B = 0
  · rw [ite_eq_left hb,hb,mul_zero,add_zero,low_scale i ha,Finset.mem_singleton]
    omega
  rw [ite_eq_right hb]
  have hi := low_scale i ha
  have hj := low_scale j hb
  rcases lt_trichotomy (scale6 i * A).natTrailingDegree (scale6 j * B).natTrailingDegree
    with hlt | heq | hgt
  · obtain ⟨hne,h⟩ := low_add _ _ (mul_ne_zero (scale6_ne _) ha) hlt
    rw [ite_eq_right (not_or.mpr ⟨hne,by omega⟩),Finset.mem_insert]
    exact .inl (by omega)
  · split
    · rw [Finset.mem_singleton]; omega
    · rename_i h
      push Not at h
      have hh := le_natTrailingDegree h.1 (n := (scale6 i * A).natTrailingDegree) (by
        intro n hn
        rw [coeff_add,coeff_eq_zero_of_lt_natTrailingDegree hn,
          coeff_eq_zero_of_lt_natTrailingDegree (hn.trans_eq heq),add_zero])
      omega
  · obtain ⟨hne,h⟩ := low_add _ _ (mul_ne_zero (scale6_ne _) hb) hgt
    rw [add_comm (scale6 j * B)] at hne h
    rw [ite_eq_right (not_or.mpr ⟨hne,by omega⟩),Finset.mem_insert,Finset.mem_singleton]
    exact .inr (by omega)

end
end Burau4.Compass
