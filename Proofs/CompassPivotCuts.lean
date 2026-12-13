import Proofs.CompassPivotRecut

/-! A family indexed by a single count. Each admissible cut must pass both the corner and odd-square tests. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open ReflectionWords (Color)

def cutTest (a : Bool) (s : List Bool) :=
  let w := wrap a s
  near w ∧ 20 ≤ w.count false ∧
  (∀ i : Color, 14 ≤ (route none w).tail.count i) ∧
  Nine.exactTest (s++[!a]) (w.count false + 1 + (!a).toNat) ∧
  Remaining s ∧ Candidate w ∧ 10 ≤ changes w ∧ 8 ≤ matched w ∧
  (∀ i, 5 + 2*losses i w ≤ touches i w) ∧
  ∀ arcs : List (List Bool), w ~r arcs.flatten → 8 ≤ arcBudget arcs

theorem cut_test {a : Bool} {s : List Bool}
    (hn : near (wrap a s)) (he : exchange (wrap a s)) : cutTest a s := by
  have hs := hn.square he
  have ho := hn.data.2.1
  have ht := (merge_iff s a _).mp (hn.seam_of_exchange he)
  obtain ⟨hl,hm⟩ := hn.minimum he
  refine ⟨hn,hl,hm,Nine.scalar_test ?_,remaining (corner_zero_of_scalar ht),
    candidate hs (odd_length hs ho) ho,hs.ten_changes ho,hs.eight_pairs ho,hs.incidence ho,
    hs.partition ho⟩
  simp [Nine.scalarJet,Nine.valueM,Nine.derivM,ht]

def cuts (q : ℕ) (a : Bool) : Set (List Bool) :=
  {s | near (wrap a s) ∧ (wrap a s).count false = q ∧
    ∀ r, (s++[!a]) ~r (r++[!a]) →
      cutTest a r ∧ ∀ b, (legs b (wrap a r)).count .long ≤ (legs b (wrap a r)).count .short}

theorem cuts_finite (q : ℕ) (a : Bool) : (cuts q a).Finite := by
  apply finite_by_length (2*q+1)
  intro s h
  have hh := h.1.data.2.2.1
  rw [h.2.1,wrap,List.length_cons,List.length_append,List.length_singleton] at hh
  omega

theorem Least.cuts {a : Bool} {s : List Bool} (h : Least (wrap a s)) :
    s ∈ Pivot.cuts ((wrap a s).count false) a := by
  refine ⟨h.fixed,rfl,fun r hr => ?_⟩
  have hh := h.recut hr
  exact ⟨cut_test hh.fixed hh.swap,hh.both⟩

theorem failure_cut (hf : ¬ Faithful) :
    ∃ q, 20 ≤ q ∧ ∃ a s, s ∈ cuts q a ∧
      pencil s 0 0 = 0 ∧ trace (pencil (wrap a s)) = X^(q+2) := by
  obtain ⟨w,hw⟩ := least_of_failure hf
  obtain ⟨a,s,rfl⟩ := hw.shape
  change Least (wrap a s) at hw
  obtain ⟨hc,ho,_,hh⟩ := hw.fixed.data
  have ht := (merge_iff s a _).mp (hw.fixed.seam_of_exchange hw.swap)
  exact ⟨_,(hw.fixed.minimum hw.swap).1,a,s,hw.cuts,corner_zero_of_scalar ht,
    ((trace_iff hc ho).mpr (hw.fixed.square hw.swap).eq).trans (by rw [hh])⟩

theorem near_trace_ne (hf : Faithful) {w : List Bool} (h : near w) :
    trace (pencil w) ≠ X^(w.count false+2) := by
  obtain ⟨hc,ho,hl,hh⟩ := h.data
  rw [← hh,ne_eq,trace_iff hc ho]
  exact faithful_iff_binary.mp hf w hc (by omega) ho

theorem faithful_iff_trace :
    Faithful ↔ ∀ q, 20 ≤ q → ∀ a, ∀ s ∈ cuts q a, trace (pencil (wrap a s)) ≠ X^(q+2) := by
  refine ⟨fun hf q _ a s hs => ?_,fun h => ?_⟩
  · rw [← hs.2.1]
    exact near_trace_ne hf hs.1
  · by_contra hf
    obtain ⟨q,hq,a,s,hs,_,ht⟩ := failure_cut hf
    exact h q hq a s hs ht

theorem faithful_iff_cuts :
    Faithful ↔ ∀ q, 20 ≤ q → ∀ a, ∀ s ∈ cuts q a, pencil s 0 0 ≠ 0 := by
  refine ⟨fun hf _ _ _ _ _ => corner_ne hf _,fun h => ?_⟩
  by_contra hf
  obtain ⟨q,hq,a,s,hs,hz,_⟩ := failure_cut hf
  exact h q hq a s hs hz

end
end Burau4.Compass.Pivot
