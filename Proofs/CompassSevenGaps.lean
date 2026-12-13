import Proofs.CompassSevenStrings

/-! Encode a word by recording the current axis exponent at each true letter. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame Heights

def indices (i : ℤ) : List Bool → List ℤ
  | [] => []
  | false::w => indices (i+1) w
  | true::w => i :: indices (-i) w

def rest (i : ℤ) : List Bool → ℤ
  | [] => i
  | false::w => rest (i+1) w
  | true::w => rest (-i) w

def product (w : List Bool) := (positive w.reverse)⁻¹

theorem product_false (w : List Bool) : product (false::w) = A * product w := by
  rw [product,product,List.reverse_cons,positive_append,mul_inv_rev,positive_cons,atom_false,
    show positive [] = 1 from rfl,mul_one,inv_inv]
  rfl

theorem product_true (w : List Bool) : product (true::w) = E * swap * product w := by
  have hh : (Heights.atom true)⁻¹ = E * swap := by
    rw [Heights.atom,mul_inv_rev,inv_ref,inv_ref]
    have he := rep_edge
    rw [rep,TurnCollection.edge,ReflectionWords.extendedFolded_symbol] at he
    rw [he,ReflectionWords.reflection_none]
  rw [product,product,List.reverse_cons,positive_append,mul_inv_rev,positive_cons,
    show positive [] = 1 from rfl,mul_one,hh]

theorem record (w : List Bool) (i : ℤ) :
    A^i * product w = pathM (indices i w) * A^(rest i w) := by
  induction w generalizing i with
  | nil => simp [indices,rest,pathM_nil,product,positive]
  | cons d w ih =>
    cases d
    · rw [indices,rest,← ih,product_false,← mul_assoc,zpow_add_one]
    · have hp := congrArg rep (pass i)
      simp only [map_mul,map_zpow,rep_a,rep_S] at hp
      rw [indices,rest,pathM_cons,mul_assoc _ (pathM _),← ih,product_true]
      rw [TurnDegrees.atom,mul_assoc (_ * A^(-i)) swap,← mul_assoc swap,← hp]
      simp only [mul_assoc,inv_mul_cancel_left,zpow_neg]




theorem signature {v w : List Bool} :
    product v = product w ↔
      pathM (indices 0 v) = pathM (indices 0 w) ∧ rest 0 v = rest 0 w := by
  have expand (u : List Bool) : product u = pathM (indices 0 u) * A^(rest 0 u) := by
    simpa using record u 0
  rw [expand,expand]
  exact ⟨fun h => (cancel_drift h).symm,fun h => by rw [h.1,h.2]⟩

theorem indices_length (w : List Bool) (i : ℤ) : (indices i w).length = w.count true := by
  induction w generalizing i with
  | nil => rfl
  | cons d w ih => cases d <;> simp [indices,ih]

def recover (i : ℤ) : List ℤ → ℤ → List Bool
  | [], j => List.replicate (j-i).toNat false
  | a::l, j => List.replicate (a-i).toNat false ++ true :: recover (-a) l j

theorem recover_shift (i : ℤ) (s : List ℤ) (j : ℤ) (h : i < s.headD j) :
    recover i s j = false :: recover (i+1) s j := by
  have hr (k : ℤ) (hh : i < k) : (k-i).toNat = (k-(i+1)).toNat+1 := by omega
  cases s with
  | nil | cons a s =>
    simp [recover] at h ⊢
    simp only [hr _ h,List.replicate_succ,List.cons_append]

theorem lower (i : ℤ) (w : List Bool) : i ≤ (indices i w).headD (rest i w) := by
  induction w generalizing i with
  | nil => exact le_rfl
  | cons d w ih =>
    cases d
    · exact le_trans (by omega : i ≤ i+1) (ih (i+1))
    · exact le_rfl

theorem recover_indices (w : List Bool) (i : ℤ) :
    recover i (indices i w) (rest i w) = w := by
  induction w generalizing i with
  | nil => simp [recover,indices,rest]
  | cons d w ih =>
    cases d
    · rw [indices,rest,recover_shift,ih]
      have := lower (i+1) w
      omega
    · simp [indices,rest,recover,ih]
end
end Burau4.Compass.Seven
