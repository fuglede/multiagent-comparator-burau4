import Proofs.CompassCommon

/-! If the fixed part is short relative to the common length,
deleting all the indicated chunks preserves the zero test. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

variable {l : List Cmd} {k : ℕ}

theorem common_entry (hw : (word 0 l).length + 2 < 3*k) (i j : Fin 3)
    (h : pencil (shortWord k l) i j = 0) : pencil (word 0 l) i j = 0 := by
  obtain ⟨s,hs,hh⟩ := common l k
  have he := hh.entry i j
  rw [h,zero_sub,Matrix.smul_apply,smul_eq_mul,mul_neg,dvd_neg] at he
  have hd := dvd_mul_of_dvd_right he s
  rw [mul_left_comm s disc,← mul_assoc s s,← pow_two,hs,one_mul] at hd
  exact low_multiple hd (by have := pencil_degree (word 0 l) i j; omega)

theorem short_closed (l : List Cmd) (k : ℕ) :
    Closed (shortWord k l) ↔ Closed (word 0 l) := by
  suffices hh : (shortWord k l).length % 3 = (word 0 l).length % 3 ∧
      (shortWord k l).count true % 3 = (word 0 l).count true % 3 by unfold Closed; omega
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons c l ih =>
    cases c with
    | fixed d => cases d <;> simp [shortWord,word] <;> omega
    | grow d m => cases d <;> simp [shortWord,word,List.count_replicate] <;> omega

theorem common_scalar (hw : 2*(word 0 l).length + 2 < 3*k)
    (h : Square (shortWord k l)) :
    pencil (word 0 l) ^ 2 = scalar (high (word 0 l) * 2) := by
  let r := word 0 l
  let p := pencil r ^ 2
  have hd (i j : Fin 3) : (p i j).natDegree ≤ 2*r.length := by
    simpa only [p,List.length_append,pencil_append,pow_two,two_mul] using pencil_degree (r++r) i j
  have he := (common l k).square
  rw [h.eq] at he
  apply forced_scalar ((short_closed _ _).mp h.closed) (p := p 0 0)
  apply Matrix.ext; intro i j
  change p i j = _
  rw [Matrix.smul_apply,Matrix.one_apply]
  have hi := he.entry i j
  change modulus k ∣ disc * (_ - p i j) at hi
  split
  · rename_i hij; subst j
    rw [smul_eq_mul,mul_one]
    have hj := he.entry 0 0
    simp only [scalar,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at hi hj
    have hh := dvd_sub hj hi
    rw [← mul_sub,sub_sub_sub_cancel_left] at hh
    apply sub_eq_zero.mp
    apply low_multiple hh
    exact lt_of_le_of_lt (Nat.add_le_add_right ((natDegree_sub_le _ _).trans
      (max_le (hd i i) (hd 0 0))) 2) hw
  · rename_i hij
    simp [scalar,hij] at hi
    rw [smul_zero]
    apply low_multiple hi
    exact lt_of_le_of_lt (Nat.add_le_add_right (hd i j) 2) hw

theorem common_square (hw : (word 0 l).length + 1 < 3*k) (h : Square (word k l))
    (ho : (word k l).length % 2 = 1) : Square (word 0 l) ∧ (word 0 l).length % 2 = 1 := by
  have he : Square (shortWord (2*k) l) := by rwa [short_even]
  have := word_mod l k 0
  exact ⟨⟨(short_closed _ _).mp he.closed,by omega,common_scalar (by omega) he⟩,by omega⟩

end
end Burau4.Compass.Ray
