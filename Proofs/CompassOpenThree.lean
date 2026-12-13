import Proofs.CompassOpenBound
import Proofs.CompassGapPairs

/-! The three-Q boundary case. The pair budget would force three
distinct residues in descending order. -/
namespace Burau4.Compass
open scoped Fin.CommRing
noncomputable section

def Descending (w : List Bool) (x y z : ℕ) : Prop :=
  badPairs w = 0 ∧ hist w 0 = x ∧ hist w 1 = 0 ∧ hist w 2 = 0 ∧
  hist w 3 = 0 ∧ hist w 4 = z ∧ hist w 5 = y

private theorem close_counts {a b c : ℤ}
    (h : (a-b)^2 + (b-c)^2 + (c-a)^2 = 2) : b ≤ a+1 ∧ c ≤ a+1 := by
  constructor
  · by_contra! h'
    have hh : (2 : ℤ)^2 ≤ (b-a)^2 := pow_le_pow_left₀ (by decide) (by omega) _
    nlinarith [sq_nonneg (b-c),sq_nonneg (c-a)]
  · by_contra! h'
    have hh : (2 : ℤ)^2 ≤ (c-a)^2 := pow_le_pow_left₀ (by decide) (by omega) _
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c)]

theorem three_descending {w : List Bool} (hz : pencil w 0 0 = 0) (hq : w.count false = 3) :
    w.length = 11 ∧ Descending w 1 1 1 := by
  have hn := corner_length hz
  have hl := corner_short hz
  have hr := (corner_center hz).1
  have hc := counts w
  rw [hq] at hl
  have ht : w.length = 11 ∧ residue w = 1 := by unfold residue at *; norm_num at hl; omega
  have hk := corner_pairs hz
  have hd : 0 ≤ spread (anchored w) := by
    unfold spread
    obtain ⟨x,y,z⟩ := misses (anchored w)
    dsimp only
    positivity
  dsimp only at hk
  rw [ht.1,ht.2,hq] at hk
  norm_num at hk
  have h0 : coord w 0 = 1 := by split_ifs at hk <;> omega
  rw [ite_eq_left h0] at hk
  have hs : spread (anchored w) = 2 ∧ badPairs (anchored w) = 0 := by omega
  simp only [anchored,ite_eq_left h0,badPairs,spread,misses] at hs
  rw [hist_misses] at hs
  have hh := close_counts hs.1
  norm_num at hh
  have he := (hist_coord w).1
  dsimp only at he
  have := hist_count w
  exact ⟨ht.1,by unfold Descending; omega⟩


private theorem first_q {w : List Bool} (h : 0 < w.count false) :
    ∃ n r, w = List.replicate n true ++ false::r := by
  induction w with
  | nil => simp at h
  | cons d w ih =>
    cases d
    · exact ⟨0,w,rfl⟩
    · obtain ⟨n,r,rfl⟩ := ih (by simpa using h)
      exact ⟨n+1,r,by rw [List.replicate_succ,List.cons_append]⟩

theorem Descending.peel {w : List Bool} {y z : ℕ} (h : Descending w 1 y z) :
    ∃ n r, w = List.replicate n true ++ false::r ∧ n % 6 = 0 ∧ Descending r y z 0 := by
  have ht := hist_count w
  unfold Descending at h
  obtain ⟨n,r,rfl⟩ := first_q (show 0 < w.count false by omega)
  simp only [pairs_skip,badPairs,hist_skip] at h
  have he : (n : Fin 6) = 0 := by
    have hu : ∀ i : Fin 6, i = (n : Fin 6) → i = 0 := by
      intro i e
      rw [← e] at h
      fin_cases i <;> norm_num [hist] at h <;> try rfl
      · rw [show (-3 : Fin 6) = 3 from rfl] at h; omega
      · rw [show (-4 : Fin 6) = 2 from rfl] at h; omega
    exact hu _ rfl
  refine ⟨n,r,rfl,?_,?_⟩
  · have := congrArg Fin.val he
    rwa [Fin.val_natCast] at this
  · norm_num [hist,he] at h
    unfold Descending
    omega

end
end Burau4.Compass
