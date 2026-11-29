import Proofs.ExteriorOddJetMatrices

/-! First-order constraints for alternating even and odd run indices. -/

namespace Burau4.ExteriorOddUnitJets

open CubePingPong ExteriorOddEndpoint

private theorem even_count (intervals : List (ℕ × ℕ))
    (he : ∀ p∈intervals, p.2%2=0) : (firstOrder intervals).count = intervals.length := by
  induction intervals with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b,k⟩ := p
    have h := he (b,k) (by simp)
    have hc := ih (fun p hp => he p (List.mem_cons_of_mem _ hp))
    simp [firstOrder, intervalJet, h, compose, evenInterval, hc, add_comm]

private theorem odd_count_scalar (intervals : List (ℕ × ℕ))
    (ho : ∀ p∈intervals, p.2%2=1) : (firstOrder intervals).count=0 ∧
      (firstOrder intervals).scalar = (intervals.map (fun p => (p.2 : ℤ)+1)).sum ∧
      0 ≤ (firstOrder intervals).scalar ∧ (intervals≠[] → 0 < (firstOrder intervals).scalar) := by
  induction intervals with
  | nil => simp [firstOrder, emptyJet]
  | cons p rest ih =>
    obtain ⟨b,k⟩ := p
    have h := ho (b,k) (by simp)
    obtain ⟨hc,hweight,hs,_⟩ := ih (fun p hp => ho p (List.mem_cons_of_mem _ hp))
    simp at hweight
    simp [firstOrder, intervalJet, h, compose, oddInterval, hc]
    omega

/-- A nonempty interval list with all negative run lengths congruent to
one modulo four is detected at minus one, for arbitrary positive magnitudes. -/
theorem all_even_runs_raw_ne_one (intervals : List (ℕ × ℕ)) (hne : intervals≠[])
    (he : ∀ p∈intervals, p.2%2=0) : ((intervals.map (fun p => run p.1 p.2)).prod)≠1 := by
  intro h
  have hc := even_count intervals he
  rw [runs_eq_one_implies_firstOrder intervals h] at hc
  have hz : (intervals.length : ℤ)=0 := hc.symm
  have hlen : intervals.length=0 := by exact_mod_cast hz
  exact hne (List.length_eq_zero_iff.mp hlen)

/-- A nonempty interval list with all negative run lengths congruent to
three modulo four is detected to first order, for arbitrary positive magnitudes. -/
theorem all_odd_runs_raw_ne_one (intervals : List (ℕ × ℕ)) (hne : intervals≠[])
    (ho : ∀ p∈intervals, p.2%2=1) : ((intervals.map (fun p => run p.1 p.2)).prod)≠1 := by
  intro h
  have hs := (odd_count_scalar intervals ho).2.2.2 hne
  rw [runs_eq_one_implies_firstOrder intervals h] at hs
  exact lt_irrefl (0 : ℤ) hs

theorem uniform_runs_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator≠b.generator))
    (intervals : List (ℕ × ℕ)) (hne : intervals≠[])
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals))
    (hparity : (∀ p∈intervals, p.2%2=0) ∨ (∀ p∈intervals, p.2%2=1)) :
    rho (foldFree (signedSyllableWord (x::xs)))≠1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  rcases hparity with he | ho
  · exact all_even_runs_raw_ne_one intervals hne he
  · exact all_odd_runs_raw_ne_one intervals hne ho

/-- An interval with even run index, then an interval with odd run index
in matrix action order. Magnitudes are indexed by magnitude minus one. -/
structure IntervalPair where
  evenIndex : ℕ
  oddIndex : ℕ
  evenHalf : ℕ
  oddHalf : ℕ

def IntervalPair.intervals (p : IntervalPair) : List (ℕ × ℕ) :=
  [(p.oddIndex,2*p.oddHalf+1), (p.evenIndex,2*p.evenHalf)]

def IntervalPair.drop (p : IntervalPair) : ℤ := (p.evenIndex : ℤ)-p.oddIndex

def IntervalPair.weight (p : IntervalPair) : ℤ := 2*((p.evenHalf : ℤ)+p.oddHalf)+3

/-- The second pair of each block acts after the first. The blocks are
listed in written matrix order. -/
def pairedIntervals (blocks : List (IntervalPair × IntervalPair)) : List (ℕ × ℕ) :=
  blocks.flatMap fun b => b.2.intervals ++ b.1.intervals

def dropBalance (b : IntervalPair × IntervalPair) : ℤ := b.1.drop-b.2.drop

def weightDefect (b : IntervalPair × IntervalPair) : ℤ :=
  b.1.weight+b.2.weight-b.1.drop-b.2.drop

def oddRunBalance (b : IntervalPair × IntervalPair) : ℤ := (b.2.oddHalf : ℤ)-b.1.oddHalf

private theorem block_step (p q : IntervalPair) (j : Jet)
    (he : j.orientation=1) (hd : j.count=0) :
    let k := compose (oddInterval ((q.oddIndex : ℤ)-1) q.oddHalf)
      (compose (evenInterval ((q.evenIndex : ℤ)-1) q.evenHalf)
        (compose (oddInterval ((p.oddIndex : ℤ)-1) p.oddHalf)
          (compose (evenInterval ((p.evenIndex : ℤ)-1) p.evenHalf) j)))
    k.orientation=1 ∧ k.count=0 ∧
    k.height = j.height+dropBalance (p,q) ∧
    k.scalar+k.height = j.scalar+j.height+weightDefect (p,q) ∧
    2*k.upperCount+3*k.scalar = 2*j.upperCount+3*j.scalar+12*oddRunBalance (p,q) := by
  simp [compose, evenInterval, oddInterval, he, hd, dropBalance, weightDefect,
    oddRunBalance, IntervalPair.drop, IntervalPair.weight]
  repeat' apply And.intro
  all_goals ring

private theorem paired_jet (blocks : List (IntervalPair × IntervalPair)) :
    let j := firstOrder (pairedIntervals blocks)
    j.orientation=1 ∧ j.count=0 ∧
    j.height = (blocks.map dropBalance).sum ∧
    j.scalar+j.height = (blocks.map weightDefect).sum ∧
    2*j.upperCount+3*j.scalar = 12*(blocks.map oddRunBalance).sum := by
  induction blocks with
  | nil => simp [pairedIntervals, firstOrder, emptyJet]
  | cons b rest ih =>
    obtain ⟨he,hd,hh,hk,hu⟩ := ih
    have h := block_step b.1 b.2 (firstOrder (pairedIntervals rest)) he hd
    simp only [pairedIntervals, List.flatMap_cons, IntervalPair.intervals, List.cons_append,
      List.nil_append, firstOrder, intervalJet_even, intervalJet_odd, List.map_cons,
      List.sum_cons] at *
    obtain ⟨he',hd',hh',hk',hu'⟩ := h
    refine ⟨he',hd',?_,?_,?_⟩
    · rw [hh', hh, add_comm]
    · rw [hk', hk, add_comm]
    · rw [hu', hu]
      change 12 * (rest.map oddRunBalance).sum + 12 * oddRunBalance b =
        12 * (oddRunBalance b + (rest.map oddRunBalance).sum)
      ring

/-- A kernel product of alternating parities must satisfy three additive
constraints, obtained in one pass through its four-interval blocks. -/
theorem paired_kernel_constraints (blocks : List (IntervalPair × IntervalPair))
    (h : ((pairedIntervals blocks).map (fun p => run p.1 p.2)).prod=1) :
    (blocks.map dropBalance).sum=0 ∧
    (blocks.map weightDefect).sum=0 ∧
    (blocks.map oddRunBalance).sum=0 := by
  have hj := runs_eq_one_implies_firstOrder _ h
  obtain ⟨_,_,hh,hk,hu⟩ := paired_jet blocks
  rw [hj] at hh hk hu
  simp only [emptyJet] at hh hk hu
  omega

private theorem weightDefect_pos (b : IntervalPair × IntervalPair)
    (h₁ : b.1.drop≤2) (h₂ : b.2.drop≤2) : 0 < weightDefect b := by
  unfold weightDefect IntervalPair.weight
  omega

private theorem sum_weightDefect_pos (blocks : List (IntervalPair × IntervalPair))
    (hne : blocks≠[]) (hdrop : ∀ b∈blocks, b.1.drop≤2 ∧ b.2.drop≤2) :
    0 < (blocks.map weightDefect).sum := by
  induction blocks with
  | nil => exact (hne rfl).elim
  | cons b rest ih =>
    have hb := hdrop b (by simp)
    have hp := weightDefect_pos b hb.1 hb.2
    simp only [List.map_cons,List.sum_cons]
    by_cases hr : rest=[]
    · simp [hr, hp]
    · exact add_pos hp (ih hr (fun a ha => hdrop a (List.mem_cons_of_mem _ ha)))

/-- Arbitrarily many alternating pairs are detected if every drop from
a run with even `k` to the following run with odd `k` is at most two. -/
theorem small_drop_raw_ne_one (blocks : List (IntervalPair × IntervalPair))
    (hne : blocks≠[]) (hdrop : ∀ b∈blocks, b.1.drop≤2 ∧ b.2.drop≤2) :
    ((pairedIntervals blocks).map (fun p => run p.1 p.2)).prod≠1 := by
  intro h
  have hzero := (paired_kernel_constraints blocks h).2.1
  exact (ne_of_gt (sum_weightDefect_pos blocks hne hdrop)) hzero

theorem paired_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator≠b.generator))
    (blocks : List (IntervalPair × IntervalPair))
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns (pairedIntervals blocks)))
    (hne : (blocks.map dropBalance).sum≠0 ∨ (blocks.map weightDefect).sum≠0 ∨
      (blocks.map oddRunBalance).sum≠0) :
    rho (foldFree (signedSyllableWord (x::xs)))≠1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  intro h
  obtain ⟨hh,hk,hu⟩ := paired_kernel_constraints blocks h
  simp [hh,hk,hu] at hne

end Burau4.ExteriorOddUnitJets
