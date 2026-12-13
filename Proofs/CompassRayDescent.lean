import Proofs.CompassCommonTrace

/-! A short remainder cannot hide a shifted trace. Hence a
single degree bound suffices for an odd square, even though its
defining matrix equation involves twice the length. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

variable {l : List Cmd} {k : ℕ}

theorem trace_descent (hw : (word 0 l).length + 2 < 6*k)
    (h : Square (word k l)) (ho : (word k l).length % 2 = 1) :
    Square (word 0 l) ∧ (word 0 l).length % 2 = 1 := by
  have he := trace_bound hw h ho
  have := word_mod l k 0
  have hc : Closed (word 0 l) := by have := h.closed; unfold Closed at *; omega
  have hi : (word 0 l).length % 2 = 1 := by omega
  exact ⟨⟨hc,by omega,(trace_iff hc hi).mp he⟩,hi⟩

theorem rem_descent {l : Runs} (hw : (remRuns (6*k) l).length + 2 < 6*k)
    (h : Square (writeRuns l)) (ho : (writeRuns l).length % 2 = 1) :
    Square (remRuns (6*k) l) ∧ (remRuns (6*k) l).length % 2 = 1 := by
  rw [← plan_base] at hw ⊢
  exact trace_descent hw (by rwa [plan_word]) (by rwa [plan_word])

def ResidueTest (s b : ℕ) (l : Runs) : Prop :=
  (∃ p ∈ l, s ≤ p.2) → s ≤ (remRuns s l).length + b

theorem corner_test {l : Runs} (h : ShortestCorner (writeRuns l))
    (hz : pencil (writeRuns l) 0 0 = 0) (k : ℕ) : ResidueTest (3*k) 2 l := by
  rintro ⟨p,hp,hn⟩
  by_contra! hlt
  exact (not_lt_of_ge hn) ((rem_length (by omega : 0 < 3*k) l).2
    (h _ (corner_rem hlt hz)) _ hp)

theorem square_test {l : Runs} (h : Shortest (writeRuns l))
    (hs : Square (writeRuns l)) (ho : (writeRuns l).length % 2 = 1)
    (k : ℕ) : ResidueTest (6*k) 2 l := by
  rintro ⟨p,hp,hn⟩
  by_contra! hlt
  obtain ⟨ht,hi⟩ := rem_descent hlt hs ho
  exact (not_lt_of_ge hn) ((rem_length (by omega : 0 < 6*k) l).2 (h _ ht hi) _ hp)

end
end Burau4.Compass.Ray
