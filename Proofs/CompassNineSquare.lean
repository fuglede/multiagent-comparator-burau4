import Proofs.CompassNineScan

/-! The squared word distributes its P steps over the nine states.
The Q contributions determine all nine multiplicities. -/
namespace Burau4.Compass.Nine
noncomputable section

def loads (i : I) (w : List Bool) := hits i (w++w)

def squareTest (w : List Bool) :=
  ∀ i : I, finish (finish i w) w = i ∧
    9*(loads i w : ℤ) + 8*w.count false = 2*w.count true + 3*fees i (w++w)

variable {w : List Bool}

theorem square_test (h : Square w) : squareTest w := by
  intro i
  have he : pencil (w++w) = scalar (high w * 2) := by
    rw [pencil_append,← pow_two,h.eq]
  obtain ⟨hs,ht⟩ := scalar_scan he i
  rw [(scan_append i w w).1] at hs
  rw [List.count_append] at ht
  have hc := h.closed
  unfold Closed at hc
  have := counts w
  unfold high at ht
  exact ⟨hs,by unfold loads; omega⟩

theorem load_bounds (h : Square w) (i : I) :
    2*w.count true ≤ 9*loads i w + 14*w.count false ∧
    9*loads i w ≤ 2*w.count true + 16*w.count false := by
  have := (square_test h i).2
  have hu := fees_bound i (w++w)
  rw [List.count_append] at hu
  omega

theorem runs_load {n : ℕ} (i : I) :
    finish i (List.replicate n true) = 0 ↔ i = 0 := by
  have hh (j : I) : move true j = 0 ↔ j = 0 := by fin_cases j <;> decide
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,finish,hh]; exact ih

theorem p_hits (i : I) (n : ℕ) :
    hits i (List.replicate n true) = if i = 0 then n else 0 := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    simp only [List.replicate_succ,hits,ih,runs_load]
    split <;> omega

theorem exit_bijective (r : List Bool) : Function.Bijective (fun i => finish i r) := by
  have hm (d : Bool) : Function.Bijective (move d) := by
    apply Finite.injective_iff_bijective.mp
    intro i j
    cases d <;> revert i j <;> decide
  induction r with
  | nil => exact Function.bijective_id
  | cons d r ih => exact (hm d).comp ih

theorem gap_bound {l r : List Bool} {n : ℕ} (h : Square w)
    (he : w++w = l ++ (List.replicate n true ++ r)) :
    9*n ≤ 2*w.count true + 16*w.count false := by
  obtain ⟨i,hi⟩ := (exit_bijective r).surjective 0
  change finish i r = 0 at hi
  have ht := (load_bounds h i).2
  rw [loads,he,(scan_append _ _ _).2.1,(scan_append _ _ _).2.1,p_hits,hi,
    ite_eq_left rfl] at ht
  omega

end
end Burau4.Compass.Nine
