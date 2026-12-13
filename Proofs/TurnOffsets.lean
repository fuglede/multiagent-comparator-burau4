import Proofs.TurnRuns

/-! Eliminate the rational offsets from strict sign assignments.
Each successive difference belongs to an open interval with integer
endpoints. The only coupling is that the differences sum to zero. -/
namespace Burau4.TurnCollection.Peak
open scoped Fin.NatCast
open Finset
variable {n : ℕ} [NeZero n]

private theorem primitive (x : Fin n → ℚ) (hx : ∑ i, x i = 0) :
    ∃ p : Fin n → ℚ, ∀ i, p i - p (i+1) = x i := by
  let f (k : ℕ) := if h : k < n then x ⟨k,h⟩ else 0
  let s (j : ℕ) := ∑ k ∈ range j, f k
  have hn : s n = 0 := (sum_fin_eq_sum_range x).symm.trans hx
  have wrap (i : Fin n) : (i+1).val = i.val+1 ∨ ((i+1).val = 0 ∧ i.val+1 = n) := by
    clear hx hn s f x
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      rw [Fin.val_add_one]
      split
      · simp [‹i = _›]
      · exact Or.inl rfl
  refine ⟨fun i => -s i.val,fun i => ?_⟩
  have he : s (i+1).val = s (i.val+1) := by
    rcases wrap i with h|⟨h,h'⟩
    · rw [h]
    · rw [h,h',hn]; simp [s]
  have hi : s (i.val+1) = s i.val + x i := by
    unfold s
    rw [sum_range_succ,show f i.val = x i by simp [f]]
  dsimp only
  rw [he,hi]
  ring

private theorem interpolate (u v : Fin n → ℚ) (h : ∀ i, u i < v i)
    (hu : ∑ i, u i < 0) (hv : 0 < ∑ i, v i) :
    ∃ p : Fin n → ℚ, ∀ i, u i < p i - p (i+1) ∧ p i - p (i+1) < v i := by
  let d := (∑ i, v i) - ∑ i, u i
  have hd : 0 < d := sub_pos.mpr (hu.trans hv)
  let t := -(∑ i, u i) / d
  have ht : 0 < t := div_pos (neg_pos.mpr hu) hd
  have hl : t < 1 := (div_lt_iff₀ hd).mpr (by unfold d; linarith)
  let x (i : Fin n) := u i + t * (v i - u i)
  have hz : ∑ i, x i = 0 := by
    unfold x
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
    change _ + t * d = 0
    rw [show t * d = _ from div_mul_cancel₀ _ hd.ne',add_neg_cancel]
  obtain ⟨p,hp⟩ := primitive x hz
  refine ⟨p,fun i => ?_⟩
  rw [hp]
  have hi := sub_pos.mpr (h i)
  unfold x
  constructor
  · exact lt_add_of_pos_right _ (mul_pos ht hi)
  · linarith [mul_lt_mul_of_pos_right hl hi]

variable (l : List (List ℤ)) [NeZero l.length] (a : Fin l.length → Bool)
/-- Difference between the two unshifted bounds. -/
def delta (i : Fin l.length) : ℤ := (info l i).j - (info l (i+1+1)).i

def lower (i : Fin l.length) : ℤ :=
  let lo := -(info l (i+1)).H
  if a i then lo else max lo (-delta l i)

def upper (i : Fin l.length) : ℤ :=
  let hi := (info l (i+1)).L
  if a i then min hi (-delta l i) else hi

def feasible : Bool :=
  decide (∀ i, lower l a i < upper l a i) &&
  decide (∑ i, lower l a i < 0) && decide (0 < ∑ i, upper l a i)

def Strict (p : Fin l.length → ℚ) : Prop :=
  ∀ i, if a i then left l p i < right l p i else right l p i < left l p i

private theorem at_edge (p : Fin l.length → ℚ) (i : Fin l.length) :
    ((lower l a i : ℚ) < p i - p (i+1) ∧ p i - p (i+1) < (upper l a i : ℚ)) ↔
    ((p i < p (i+1) + (info l (i+1)).L ∧ p (i+1) < p i + (info l (i+1)).H) ∧
    if a i then left l p i < right l p i else right l p i < left l p i) := by
  cases h : a i <;>
    simp [lower,upper,h,delta,left,right,lt_min_iff,max_lt_iff] <;>
    constructor <;> intro ht <;> repeat' first | constructor | linarith

private theorem intervals (p : Fin l.length → ℚ) :
    (∀ i, (lower l a i : ℚ) < p i - p (i+1) ∧ p i - p (i+1) < (upper l a i : ℚ)) ↔
      Allowed l p ∧ Strict l a p := by
  simp only [at_edge,forall_and]
  constructor
  · rintro ⟨⟨h,k⟩,s⟩
    exact ⟨fun i => by simpa only [sub_add_cancel] using And.intro (h (i-1)) (k (i-1)),s⟩
  · rintro ⟨h,s⟩
    have hh (i : Fin l.length) := h (i+1)
    simp only [add_sub_cancel_right] at hh
    exact ⟨⟨fun i => (hh i).1,fun i => (hh i).2⟩,s⟩

theorem feasible_iff :
    feasible l a = true ↔ ∃ p, Allowed l p ∧ Strict l a p := by
  simp only [feasible,Bool.and_eq_true,decide_eq_true_eq,← intervals]
  constructor
  · rintro ⟨⟨h,hu⟩,hv⟩
    refine interpolate _ _ (fun i => by exact_mod_cast h i) ?_ ?_
    · rw [← Int.cast_sum]; exact_mod_cast hu
    · rw [← Int.cast_sum]; exact_mod_cast hv
  · rintro ⟨p,h⟩
    have hz : ∑ i, (p i - p (i+1)) = 0 := by
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin l.length)) p).symm
    have hu := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (h i).1)
    have hv := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (h i).2)
    rw [hz,← Int.cast_sum] at hu hv
    exact ⟨⟨fun i => by exact_mod_cast (h i).1.trans (h i).2,by exact_mod_cast hu⟩,
      by exact_mod_cast hv⟩

theorem feasible_runs (hr : Reduced l) (he : matrixPath l = 1) (hf : feasible l a = true) :
    2 < (starts a).card := by
  obtain ⟨p,hp,hs⟩ := (feasible_iff l a).mp hf
  apply three_runs l p hr he hp
  intro i
  have hh := hs i
  split at hh <;> simp [*,le_of_lt hh]

/-- If both signs occur, assigning ties does not enlarge the set of
realizable patterns. The unused endpoint on each side provides slack. -/
theorem feasible_iff_fits (ht : ∃ i, a i = true) (hf : ∃ i, a i = false) :
    feasible l a = true ↔ ∃ p, Allowed l p ∧ Fits l p a := by
  constructor
  · intro h
    obtain ⟨p,hp,hs⟩ := (feasible_iff l a).mp h
    refine ⟨p,hp,fun i => ?_⟩
    have hh := hs i
    split at hh <;> simp [*,le_of_lt hh]
  · rintro ⟨p,hp,hs⟩
    let x := fun i => p i - p (i+1)
    have hz : ∑ i, x i = 0 := by
      unfold x
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin l.length)) p).symm
    have hh (i : Fin l.length) :
        (lower l a i : ℚ) ≤ x i ∧ x i ≤ upper l a i ∧
        (a i = true → (lower l a i : ℚ) < x i) ∧
        (a i = false → x i < upper l a i) := by
      have u := hp (i+1)
      rw [add_sub_cancel_right] at u
      have v := hs i
      cases h : a i <;>
        simp [h,lower,upper,delta,left,right,x,le_min_iff,max_le_iff] at v ⊢ <;>
        constructor <;> repeat' first | constructor | linarith
    obtain ⟨j,hj⟩ := ht
    obtain ⟨k,hk⟩ := hf
    have hu := sum_lt_sum (s := univ) (fun i _ => (hh i).1)
      ⟨j,mem_univ _,(hh j).2.2.1 hj⟩
    have hv := sum_lt_sum (s := univ) (fun i _ => (hh i).2.1)
      ⟨k,mem_univ _,(hh k).2.2.2 hk⟩
    rw [hz,← Int.cast_sum] at hu hv
    simp only [feasible,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨fun i => ?_,by exact_mod_cast hu⟩,by exact_mod_cast hv⟩
    have hi := hh i
    have : (lower l a i : ℚ) < upper l a i := by
      cases h : a i
      · exact hi.1.trans_lt (hi.2.2.2 h)
      · exact (hi.2.2.1 h).trans_le hi.2.1
    exact_mod_cast this

end Burau4.TurnCollection.Peak

namespace Burau4.TurnCollection

/-- It suffices to rule out identities on words where every feasible
cyclic sign pattern has at least three false-to-true transitions. -/
theorem faithful_iff_feasible_runs :
    Faithful ↔ ∀ (l : List (List ℤ)) [NeZero l.length], Reduced l →
      admissible l = true → Windows.allSplits l = true → threeRuns l = true →
      (∀ a, Peak.feasible l a = true → 2 < (Peak.starts a).card) → matrixPath l ≠ 1 := by
  rw [faithful_iff_runs]
  refine ⟨fun h l _ hr ha hw ht _ => h l hr ha hw ht,?_⟩
  intro h l hr ha hw ht he
  have hn : l ≠ [] := by rintro rfl; contradiction
  have : NeZero l.length := ⟨fun h => hn (List.length_eq_zero_iff.mp h)⟩
  exact h l hr ha hw ht (fun a => Peak.feasible_runs l a hr he) he

end Burau4.TurnCollection
