import Proofs.TurnPeak

/-! A cyclic sign criterion. Ties can be assigned either sign,
independently, without losing the lower bound on sign changes. -/
namespace Burau4.TurnCollection.Peak
open TurnDegrees
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- Count false-to-true transitions around the cycle. -/
def starts (a : Fin n → Bool) := Finset.univ.filter fun i => a (i-1) = false ∧ a i = true

private theorem priorities (a : Fin n → Bool) (hc : ∀ i, ∃ j, a j ≠ a i) :
    ∃ r : Fin n → ℤ, ∀ i, (a i = true → r (i+1) < r i) ∧ (a i = false → r i < r (i+1)) := by
  have ex (i : Fin n) : ∃ k : ℕ, a (i + (Nat.cast k : Fin n)) ≠ a i := by
    obtain ⟨j,hj⟩ := hc i
    exact ⟨(j-i).val,by rw [Fin.cast_val_eq_self,add_sub_cancel]; exact hj⟩
  let d (i : Fin n) := Nat.find (ex i)
  have spec (i : Fin n) : a (i + (Nat.cast (d i) : Fin n)) ≠ a i := Nat.find_spec (ex i)
  have pos (i : Fin n) : 0 < d i := by
    have := spec i
    by_contra! h
    simp [show d i = 0 by omega] at this
  have lt (i : Fin n) (h : a (i+1) = a i) : d (i+1) < d i := by
    have hi := pos i
    have hs : d (i+1) ≤ d i - 1 := by
      apply Nat.find_min' (ex (i+1))
      rw [h,add_assoc,← Nat.cast_one,← Nat.cast_add,show 1+(d i-1) = d i by omega]
      exact spec i
    omega
  refine ⟨fun i => if a i then (d i : ℤ) else -(d i : ℤ),?_⟩
  intro i
  have := pos i
  have := pos (i+1)
  have h := lt i
  cases h₀ : a i <;> cases h₁ : a (i+1) <;> simp [h₀,h₁] at h ⊢ <;> omega

private theorem wrap (i : Fin n) (h : (i+1).val ≤ i.val) : i = -1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [Fin.val_add_one] at h
    split at h
    · apply Fin.ext
      rw [Fin.coe_neg_one,‹i = _›,Fin.val_last]
    · omega

variable (l : List (List ℤ)) [NeZero l.length] (p : Fin l.length → ℚ)

/-- Assign true when the left bound is smaller, false when the
right bound is smaller, and either value at equality. -/
def Fits (a : Fin l.length → Bool) : Prop :=
  ∀ i, if a i then left l p i ≤ right l p i else right l p i ≤ left l p i

private theorem values (hr : Reduced l) (he : matrixPath l = 1) (ha : Allowed l p)
    (a : Fin l.length → Bool) (hf : Fits l p a) :
    ∀ i, ∃ j, a j ≠ a i := by
  by_contra! h
  obtain ⟨i,hi⟩ := h
  cases hb : a i with
  | false =>
    let r := fun j : Fin l.length => (j.val : ℤ)
    have hcard := three_peaks l p r hr he ha
    suffices (peaks l p r).card ≤ 1 by omega
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hw (j) (hj : j ∈ peaks l p r) : j = -1 := by
      have hh := hf j
      simp only [hi j,hb,Bool.false_eq_true,↓reduceIte] at hh
      have ht := (Finset.mem_filter.mp hj).2
      simp only [possible,decide_eq_true_eq] at ht
      have h := ht.2.1 (le_antisymm ht.1 hh)
      unfold r at h
      exact wrap j (by omega)
    exact (hw x hx).trans (hw y hy).symm
  | true =>
    let r := fun j : Fin l.length => -(j.val : ℤ)
    have hcard := three_peaks l p r hr he ha
    suffices (peaks l p r).card ≤ 1 by omega
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hw (j) (hj : j ∈ peaks l p r) : j-1 = -1 := by
      have hh := hf (j-1)
      simp only [hi (j-1),hb,↓reduceIte] at hh
      have ht := (Finset.mem_filter.mp hj).2
      simp only [possible,decide_eq_true_eq] at ht
      have h := ht.2.2.2 (le_antisymm hh ht.2.2.1)
      apply wrap
      rw [sub_add_cancel]
      unfold r at h
      omega
    exact sub_left_injective ((hw x hx).trans (hw y hy).symm)

/-- Regardless of the assignment at ties, the cyclic list of
comparisons must have at least three runs of each sign. -/
theorem three_runs (hr : Reduced l) (he : matrixPath l = 1) (ha : Allowed l p)
    (a : Fin l.length → Bool) (hf : Fits l p a) :
    2 < (starts a).card := by
  obtain ⟨r,h⟩ := priorities a (values l p hr he ha a hf)
  apply lt_of_lt_of_le (three_peaks l p r hr he ha) (Finset.card_le_card ?_)
  intro i hi
  have ht := (Finset.mem_filter.mp hi).2
  simp only [possible,decide_eq_true_eq] at ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
  · by_contra! hne
    have e : a (i-1) = true := by simpa using hne
    have hc := hf (i-1)
    simp only [e,↓reduceIte] at hc
    have hs := (h (i-1)).1 e
    rw [sub_add_cancel] at hs
    exact hs.not_ge (ht.2.2.2 (le_antisymm hc ht.2.2.1))
  · by_contra! hne
    have e : a i = false := by simpa using hne
    have hc := hf i
    simp only [e,Bool.false_eq_true,↓reduceIte] at hc
    exact ((h i).2 e).not_ge (ht.2.1 (le_antisymm ht.1 hc))

theorem zero_allowed (hr : Reduced l) : Allowed l 0 := by
  intro i
  obtain ⟨hn,hc⟩ := hr _ (List.getElem_mem i.isLt)
  have hp : (0 : ℤ) < (info l i).H ∧ 0 < (info l i).L := by
    unfold info
    generalize l[i.val] = w at *
    cases w with
    | nil => contradiction
    | cons x w =>
      induction w generalizing x with
      | nil => simp [profile]
      | cons y w ih =>
        obtain ⟨_,hc⟩ := List.isChain_cons_cons.mp hc
        have := ih y (by simp) hc
        rw [profile]
        dsimp
        omega
  simp only [Pi.zero_apply,zero_add]
  exact ⟨by exact_mod_cast hp.2,by exact_mod_cast hp.1⟩

/-- Give each tie the sign of the next strict comparison in cyclic order.
If every comparison ties, return a constant sign. -/
def sign : ℕ → Fin l.length → Bool
  | 0, _ => false
  | n+1, i =>
    if left l p i = right l p i then sign n (i+1)
    else decide (left l p i < right l p i)

def runs := (starts (sign l p (l.length+1))).card

theorem runs_ge_three (hr : Reduced l) (he : matrixPath l = 1) (ha : Allowed l p) :
    3 ≤ runs l p := by
  apply three_runs l p hr he ha
  intro i
  rw [sign]
  split
  · next h => simp [h]
  · simp only [decide_eq_true_eq]
    split <;> first | exact le_of_lt (by assumption) | exact le_of_not_gt (by assumption)

end Burau4.TurnCollection.Peak

namespace Burau4.TurnCollection

/-- Count alternations of the last index of a segment versus the
first index two turns later, ignoring ties. -/
def threeRuns (l : List (List ℤ)) : Bool :=
  if h : l.length = 0 then false
  else
    haveI : NeZero l.length := ⟨h⟩
    decide (3 ≤ Peak.runs l 0)

theorem threeRuns_of_identity {l : List (List ℤ)} (hr : Reduced l) (hn : l ≠ [])
    (he : matrixPath l = 1) : threeRuns l = true := by
  have : NeZero l.length := ⟨fun h => hn (List.length_eq_zero_iff.mp h)⟩
  rw [threeRuns,dite_eq_right (NeZero.ne l.length)]
  exact decide_eq_true (Peak.runs_ge_three l 0 hr he (Peak.zero_allowed l hr))

theorem faithful_iff_runs :
    Faithful ↔ ∀ l, Reduced l → admissible l = true → Windows.allSplits l = true →
      threeRuns l = true → matrixPath l ≠ 1 := by
  rw [faithful_iff_splits]
  refine ⟨fun h l hr ha hw _ => h l hr ha hw,?_⟩
  intro h l hr ha hw he
  have hn : l ≠ [] := by rintro rfl; contradiction
  exact h l hr ha hw (threeRuns_of_identity hr hn he) he

end Burau4.TurnCollection
