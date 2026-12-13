import Proofs.CompassNineBoth

/-! The line test now starts at eight Q's. For odd squares we can
first decide feasibility for whole families of runs modulo six. -/
namespace Burau4.Compass.Nine
open Polynomial
noncomputable section

theorem return_eight {w : List Bool} (hr : OpenSlot.Carries w true) (hq : false ∈ w) :
    8 ≤ w.count false := by
  obtain ⟨_,ht,hu,_⟩ := hr.minimal hq
  exact (eight ht).trans hu

def lines (q : ℕ) : Set (List Bool) :=
  {w | w ∈ OpenSlot.lineFamily q ∧ total w = 4*(OpenSlot.scanShift w : ℤ)}

theorem finite_lines (q : ℕ) : (lines q).Finite :=
  (OpenSlot.finite_lines q).subset fun _ h => h.1

theorem faithful_iff_lines :
    Faithful ↔ ∀ q, 8 ≤ q → ∀ w ∈ lines q, link w ≠ OpenSlot.predictedLink w := by
  constructor
  · intro hf q hq w hw
    exact OpenSlot.faithful_iff_lines.mp hf _ (by omega) w hw.1
  · intro h
    by_contra hf
    obtain ⟨w,hw⟩ := OpenSlot.minimalLine_of_not_faithful hf
    have hp : link w = phase w (OpenSlot.scanShift w) * disc :=
      (OpenSlot.carries_iff_predicted _).mp hw.returns
    exact h _ (eight hw) w ⟨hw.tests,cost_return hw.returns hp⟩ hp

theorem reduce (m : Runs) :
    ∃ l : Runs, l.length = m.length ∧ (∀ p ∈ l, p.2 < 6) ∧ Extends l m := by
  induction m with
  | nil => exact ⟨[],rfl,by simp,.nil⟩
  | cons p m ih =>
    obtain ⟨l,hl,hb,he⟩ := ih
    obtain ⟨d,n⟩ := p
    refine ⟨(d,n%6)::l,by simp [hl],?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hs
      · exact Nat.mod_lt _ (by decide)
      · exact hb _ hs
    · simpa only [Nat.mod_add_div] using Extends.cons d (n%6) (n/6) he


theorem faithful_iff_templates :
    Faithful ↔ ∀ l : Runs, 10 ≤ l.length → l.length % 2 = 0 →
      (∀ p ∈ l, p.2 < 6) → ¬ clean l → possible l → mixed l →
      ∀ k : ℕ, minimum l + 12*k ≤ l.length * runBound l.length →
      ∀ m : Runs, Extends l m → (∀ p ∈ m, p.2 < runBound l.length) →
        let w := writeRuns m
        w.length = minimum l + 12*k → 3 ≤ w.length → w.length % 2 = 1 →
        linearTest m → (pencil w).trace ≠ X^high w := by
  constructor
  · intro hf l _ _ _ _ _ _ k _ m _ _ _ _ hn ho ht he
    have hc := ((joint_iff m).mp ht).1
    exact faithful_iff_binary.mp hf _ hc hn ho ((trace_iff hc ho).mp he)
  · intro h
    by_contra hf
    obtain ⟨_,w,hw,hs,hm⟩ := minimal_witness hf
    have hc : Candidate w := hw.1.1.2.2.2.1
    have ho := hc.2.2.1
    obtain ⟨m,hr,hl⟩ := hs.cyclic_runs ho
    have he := hr.perm.length_eq
    have ht := hs.rotate hr
    have hi : (writeRuns m).length % 2 = 1 := he ▸ ho
    have hu : Shortest (writeRuns m) := fun r hs hi => by rw [← he]; exact hm _ hs hi
    have hd := linear_of_square ht
    obtain ⟨l,hb,hp,hx⟩ := reduce m
    obtain ⟨ha,hg,k,hk⟩ := (spectrum l _ ht.nonempty).mp ⟨m,hx,(joint_iff m).mp hd,rfl⟩
    exact h l (by rw [hb,hl]; exact hs.ten_changes ho) (by rw [hb,hl]; exact changes_even w)
      hp (fun e => excludes e hx ht) ha hg k (by rw [← hk,← he,hb,hl]; exact hm.by_changes hs ho)
      m hx (by rw [hb]; exact hu.runs ht hi) hk (odd_length ht hi) hi hd
      ((trace_iff ht.closed hi).mpr ht.eq)


theorem pattern_minimum : minimum pattern = 39 := by
  have he : moment (residues pattern) = (scanMoment (residues pattern)).2.2.2 := by
    rw [scanMoment_spec]
  simp only [minimum,budget,mass,demand,target,offset,he]
  decide +kernel

/-- All feasible lengths occur even with both first jets imposed.
No extension of this template gives a square. -/
theorem pattern_lengths (n : ℕ) :
    (∃ l, Extends pattern l ∧
      let w := writeRuns l
      w.length = n ∧ joint w ∧ same (pencil w ^ 2) (scalar (high w * 2))) ↔
      ∃ k : ℕ, n = 39 + 12*k := by
  constructor
  · rintro ⟨l,h,hn,hj,_⟩
    obtain ⟨_,k,hk,_⟩ := (lengths_iff pattern n).mp ⟨l,h,hj,hn⟩
    exact ⟨k,by rwa [pattern_minimum] at hk⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨hl,hj,ht,_⟩ := both_tests k
    exact ⟨_,in_pattern k,hl,hj,ht⟩

end
end Burau4.Compass.Nine
