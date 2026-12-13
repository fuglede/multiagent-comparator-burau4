import Proofs.CompassTwoRuns

/-! Arbitrary two-run pieces separated by at least five P steps
cannot yield a square relation. An extra final P run of length at
least three suffices to rule out even a vanishing corner. -/
namespace Burau4.Compass
noncomputable section

def separated (s : List (ℕ × ℕ × ℕ × ℕ)) :=
  s.flatMap fun (k,a,n,b) =>
    List.replicate (k+5) true ++ twoRuns (a+1) n (b+1)

theorem separated_flow (s : List (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (hi : i ≤ 2) :
    ∃ j ≤ 2, Flow i j (separated s) := by
  induction s generalizing i with
  | nil => exact ⟨i,hi,.empty i⟩
  | cons p s ih =>
    obtain ⟨k,a,n,b⟩ := p
    have hr : twoRuns (a+1) n (b+1) ≠ [] := by simp [twoRuns,join]
    have he := low_two_runs (a+1) n (b+1)
    obtain ⟨j,hj,hf⟩ := ih _ he
    exact ⟨j,hj,Flow.append (.piece (m := i) (n := k+5) hr (by omega)) hf⟩

theorem no_separated (s : List (ℕ × ℕ × ℕ × ℕ)) : ¬ Square (separated s) := by
  obtain ⟨_,hj,hf⟩ := separated_flow s 2 le_rfl
  exact hf.no_square hj

theorem corner_separated (s : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ) :
    pencil (separated s ++ List.replicate (k+3) true) 0 0 ≠ 0 := by
  obtain ⟨_,hj,hf⟩ := separated_flow s 2 le_rfl
  have he : low false true [] = 0 := by
    simp [low,bridge,pencil,edge,projector]
  simpa [join] using hf.corner (l := []) (r := []) (n := k+3)
    (by rw [empty_low]; omega) (by omega)

end
end Burau4.Compass
