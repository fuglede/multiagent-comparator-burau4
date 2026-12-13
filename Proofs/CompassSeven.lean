import Proofs.CompassGapPairs

/-! The required run and the pair correction rule out the first
stratum allowed by the uncorrected quadratic estimate. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem Square.seven {l : List Bool} (h : Square l) (hn : 3 ≤ l.length)
    (ho : l.length % 2 = 1) (hm : l.count false < l.count true) :
    7 ≤ l.count false ∧ l.length + l.count false + 6 ≤ (l.count false)^2 := by
  have he := h.mem_stratum hn ho hm
  have hs := six_le he
  have hb := h.improved (by omega)
  refine ⟨?_,hb⟩
  have := length_min he.2.2.2.1
  by_contra! hlt
  rw [show l.count false = 6 by omega] at hb
  omega

theorem Square.seven_minority {l : List Bool} (h : Square l) (hn : 3 ≤ l.length)
    (ho : l.length % 2 = 1) :
    7 ≤ minority l ∧ l.length + minority l + 6 ≤ (minority l)^2 := by
  have := counts l
  unfold minority
  rcases lt_or_ge (l.count false) (l.count true) with he|he
  · rw [min_eq_left he.le]
    exact h.seven hn ho he
  · have hf : (flip l).length = l.length := List.length_map _
    have hg : (flip l).count false < (flip l).count true := by
      rw [(flip_counts _).1,(flip_counts _).2]
      omega
    rw [min_eq_right he,← (flip_counts l).1,← hf]
    exact h.flip_dir.seven (by omega) (by omega) hg

theorem Square.seven_lengths {l : List Bool} (h : Square l) (hn : 3 ≤ l.length)
    (ho : l.length % 2 = 1) (hq : l.count false = 7) :
    l.length = 29 ∨ l.length = 35 := by
  have := length_min (candidate h hn ho)
  have := counts l
  have hc := h.closed
  unfold Closed at hc
  have hb := h.improved (by omega)
  rw [hq] at hb
  omega

theorem faithful_iff_seven :
    Faithful ↔ ∀ m, 7 ≤ m → ∀ l ∈ stratum m,
      l.length + m + 6 ≤ m^2 → (pencil l).trace ≠ X ^ high l := by
  rw [faithful_iff_strata]
  refine ⟨fun h m _ l hl _ => h m l hl,?_⟩
  intro ht m l hl he
  have hc := hl.2.2.2.1
  have h : Square l := ⟨hc.1,by have := hc.2.1; omega,(trace_iff hc.1 hc.2.2.1).mp he⟩
  have hg := h.seven hc.2.1 hc.2.2.1 (by rw [hl.1]; exact hl.2.1)
  rw [hl.1] at hg
  exact ht m hg.1 l hl hg.2 he

end
end Burau4.Compass
