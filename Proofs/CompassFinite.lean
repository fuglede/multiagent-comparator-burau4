import Proofs.CompassGapValue

/-! The minority count bounds both corner zeros and closed roots.
A majority P run has to pay for the directional imbalance as well. -/
namespace Burau4.Compass
noncomputable section

def minority (l : List Bool) := min (l.count false) (l.count true)

theorem counts (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons d l ih => cases d <;> simp <;> omega

theorem flip_counts (l : List Bool) :
    (flip l).count false = l.count true ∧ (flip l).count true = l.count false :=
  ⟨List.count_map_of_injective l (!·) (by decide) true,
    List.count_map_of_injective l (!·) (by decide) false⟩

theorem Square.balance {n : ℕ} {r : List Bool} (h : Square (List.replicate n true ++ r)) :
    3*n + (List.replicate n true ++ r).count true + 3*(opposite r).natTrailingDegree =
      (List.replicate n true ++ r).count false + 3*low false false r := by
  have := h.forced
  have := counts r
  simp [List.count_replicate]
  omega

theorem Square.major_run {n : ℕ} {r : List Bool} (h : Square (List.replicate n true ++ r))
    (hm : (List.replicate n true ++ r).count false < (List.replicate n true ++ r).count true) :
    n < low false false r := by
  have := h.balance
  omega

theorem Square.length_le {l : List Bool} (h : Square l) :
    l.length ≤ 2*l.count false + 3*cap (l.count false) := by
  have he := Square.balance (n := 0) (r := l) h
  have hd := low_cap l false false
  simp only [List.replicate_zero,List.nil_append] at he
  simp only [cost,Bool.toNat_false,zero_add,add_zero] at hd
  have := counts l
  omega

theorem Square.minority_le {l : List Bool} (h : Square l) :
    l.length ≤ 2*minority l + 3*cap (minority l) := by
  unfold minority
  rcases min_choice (l.count false) (l.count true) with he|he <;> rw [he]
  · exact h.length_le
  · have hh := h.flip_dir.length_le
    rwa [(flip_counts _).1,show (flip l).length = l.length from List.length_map _] at hh

theorem cap_mono : Monotone cap := by
  intro i j h
  have := Nat.pow_le_pow_right (n := 3) (by decide) h
  unfold cap
  omega

theorem finite_by_length {s : Set (List Bool)} (m : ℕ) (h : ∀ l ∈ s, l.length ≤ m) :
    s.Finite := by
  apply Set.Finite.subset ((Set.finite_Iic m).biUnion fun i _ =>
    Set.finite_range (List.Vector.toList (α := Bool) (n := i)))
  intro l hl
  exact Set.mem_biUnion (h l hl) ⟨⟨l,rfl⟩,rfl⟩

theorem finite_corners (m : ℕ) :
    {l : List Bool | minority l ≤ m ∧ pencil l 0 0 = 0}.Finite := by
  apply finite_by_length (cap (m+2))
  rintro l ⟨hm,hz⟩
  have ha := minority_cap hz
  have hb := cap_mono (Nat.add_le_add_right hm 2)
  unfold minority at hb
  omega

theorem finite_squares (m : ℕ) :
    {l : List Bool | minority l ≤ m ∧ Square l}.Finite := by
  apply finite_by_length (2*m + 3*cap m)
  rintro l ⟨hm,hz⟩
  have := cap_mono hm
  have := hz.minority_le
  omega

end
end Burau4.Compass
