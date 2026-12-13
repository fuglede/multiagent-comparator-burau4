import Proofs.CompassGap

/-! Sum the separate run bounds. Padding either end by one
virtual Q allows the four different boundary conditions. -/
namespace Burau4.Compass
open Finset
noncomputable section

private theorem leading_run (l : List Bool) :
    (∃ n, l = List.replicate n true) ∨ ∃ n r, l = List.replicate n true ++ false :: r := by
  induction l with
  | nil => exact .inl ⟨0,rfl⟩
  | cons d l ih =>
    cases d
    · exact .inr ⟨0,l,rfl⟩
    · rcases ih with ⟨n,rfl⟩|⟨n,r,rfl⟩
      · exact .inl ⟨n+1,rfl⟩
      · exact .inr ⟨n+1,r,rfl⟩

theorem sum_all_runs (l : List Bool) (A : ℕ → ℕ) (s : ℕ)
    (h : ∀ p n r, l = p ++ List.replicate n true ++ r → n ≤ A (s + p.count false)) :
    l.length ≤ l.count false + ∑ i ∈ range (l.count false + 1), A (s+i) := by
  generalize eq : l.length = k
  induction k using Nat.strong_induction_on generalizing s l with
  | ind k ih =>
    subst k
    rcases leading_run l with ⟨n,rfl⟩|⟨n,r,rfl⟩
    · simpa [List.count_replicate] using h [] n [] (by simp)
    · have h0 : n ≤ A s := by simpa using h [] n (false::r) rfl
      have hh := ih r.length (by simp; omega) r (s+1) (by
        intro p m u he
        have hx := h (List.replicate n true ++ false :: p) m u (by simp [he])
        simpa [List.count_replicate,add_assoc,add_comm,add_left_comm] using hx) rfl
      have hc : (List.replicate n true ++ false::r).count false = r.count false + 1 := by simp [List.count_replicate]
      rw [hc,sum_range_succ']
      simp only [List.length_append,List.length_replicate,List.length_cons,add_zero]
      simp only [add_assoc,add_comm,add_left_comm] at hh ⊢
      omega

def cap (m : ℕ) := 2*3^m - 1

def gapCap (m i : ℕ) := if i = 0 ∨ m ≤ i then 0 else cap i + cap (m-i)

private theorem inner_sum (n : ℕ) :
    (∑ i ∈ range n, cap (i+1)) + n + 3 = 3^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ _ (n+1)]
    unfold cap at *
    omega

theorem gap_sum (n : ℕ) :
    (∑ i ∈ range (n+1+1), gapCap (n+1) i) + (n+1) + 2 ≤ cap (n+1) := by
  rw [sum_range_succ,sum_range_succ']
  have hz : gapCap (n+1) 0 = 0 := by simp [gapCap]
  have hn : gapCap (n+1) (n+1) = 0 := by simp [gapCap]
  have he : (∑ i ∈ range n, gapCap (n+1) (i+1)) =
      (∑ i ∈ range n, (cap (i+1) + cap (n-1-i+1))) := by
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    rw [gapCap,ite_eq_right (by omega),show n+1-(i+1) = n-1-i+1 by omega]
  rw [he,sum_add_distrib,sum_range_reflect (fun j => cap (j+1)) n,hz,hn]
  have := inner_sum n
  unfold cap at *
  omega


theorem cap_join {i j : ℕ} (hi : 0 < i) (hj : 0 < j) : cap i + cap j ≤ cap (i+j) := by
  have ha := Nat.pow_le_pow_right (n := 3) (by decide) (show i+1 ≤ i+j by omega)
  have hb := Nat.pow_le_pow_right (n := 3) (by decide) (show j+1 ≤ i+j by omega)
  rw [pow_succ] at ha hb
  unfold cap
  omega

def cost (a b : Bool) (l : List Bool) := a.toNat + l.count false + b.toNat

theorem size_of_gaps {l : List Bool} {a b : Bool} (hm : 0 < cost a b l)
    (h : ∀ p n r, l = p ++ List.replicate n true ++ r →
      n ≤ gapCap (cost a b l) (a.toNat + p.count false)) : l.length + 2 ≤ cap (cost a b l) := by
  let m := cost a b l
  have hh := sum_all_runs l _ _ h
  have hk : ∑ i ∈ range (a.toNat + (l.count false + 1)), gapCap m i ≤
      ∑ i ∈ range (m+1), gapCap m i := by
    apply sum_le_sum_of_subset_of_nonneg
    · apply range_mono
      unfold m cost
      omega
    · intros; omega
  rw [sum_range_add] at hk
  have hb : l.count false ≤ m := by unfold m cost; omega
  have he : (∑ i ∈ range (m+1), gapCap m i) + m + 2 ≤ cap m := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from hm.ne')
    rw [hk]; exact gap_sum _
  change l.length + 2 ≤ cap m
  unfold m at *
  omega

end
end Burau4.Compass
