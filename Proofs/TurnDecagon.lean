import Proofs.TurnMasks

/-! Local Laurent cancellation and the maximum principle force two
distinct singleton ties in every reduced identity of length ten. -/
namespace Burau4.TurnCollection.Interior

def small (s : Site) := s.gap ≤ 1 ∨ (s.gap = 2 ∧ s.single = false)

def pairIn : List Site → Prop
  | s::t::l => (small s ∧ small t) ∨ pairIn (t::l)
  | _ => False

private theorem pair_at (p q : List Site) (s t : Site) (hs : small s) (ht : small t) :
    pairIn (p ++ s::t::q) := by
  induction p with
  | nil => exact Or.inl ⟨hs,ht⟩
  | cons a p ih => cases p <;> exact Or.inr ih

theorem from_close {l : List Site} (h : Close l) : pairIn l := by
  rcases h with ⟨p,q,s,t,rfl,h⟩|⟨p,q,s,t,u,rfl,hs,_,ht⟩
  · apply pair_at <;> left <;> simp only [Adjacent,Drop] at h <;> omega
  · exact pair_at p (u::q) s t (Or.inl (by rw [hs.1]; decide)) (Or.inr ⟨ht.1,ht.2.2⟩)

/-- Break non-singleton ties by comparing the two ends of the middle
segment. A gap at most two at such a tie forces a descending pair. -/
private def mark (d : ℤ) (b : List ℤ) : ℤ :=
  if d = 0 then
    if b.length = 1 then 0 else if (profile b).j < (profile b).i then -1 else 1
  else d

private def label (rev : Bool) (a b c : List ℤ) : ℤ :=
  if rev then -mark (difference c.reverse a.reverse) b.reverse
  else mark (difference a c) b

private theorem small_le {a b c : List ℤ} (rev : Bool)
    (hb : b ≠ [] ∧ b.IsChain (· ≠ ·)) (hs : small (site a b c)) :
    label rev a b c ≤ 0 := by
  have hn := length_le b
  simp only [small,site,decide_eq_false_iff_not] at hs
  rw [label,back_diff]
  unfold mark difference
  match b with
  | [] => simp at hb
  | [i] =>
    simp [profile] at hs ⊢
    split_ifs <;> omega
  | [i,j] =>
    simp [profile] at hs hb ⊢
    split_ifs <;> omega
  | i::j::k::l =>
    simp only [List.length_cons,Nat.cast_succ] at hn
    split_ifs <;> omega

private theorem forward (rev : Bool) (a b c d e f g h i j : List ℤ)
    (hr : Reduced [a,b,c,d,e,f,g,h,i,j]) (he : matrixPath [a,b,c,d,e,f,g,h,i,j] = 1) :
    span (decide (label rev b c d ≤ 0)) (decide (label rev c d e ≤ 0))
      (decide (label rev d e f ≤ 0)) (decide (label rev e f g ≤ 0))
      (decide (label rev f g h ≤ 0)) (decide (label rev g h i ≤ 0)) = true := by
  have ht := from_close (necessary hr (by simp) he).2.2
  change pairIn (sites [b,c,d,e,f,g,h,i]) at ht
  simp only [sites,pairIn,or_false] at ht
  simp only [span,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases ht with ha|ha|ha|ha|ha
  · left; left; left; left
    exact ⟨small_le rev (hr _ (by simp)) ha.1,small_le rev (hr _ (by simp)) ha.2⟩
  · left; left; left; right
    exact ⟨small_le rev (hr _ (by simp)) ha.1,small_le rev (hr _ (by simp)) ha.2⟩
  · left; left; right
    exact ⟨small_le rev (hr _ (by simp)) ha.1,small_le rev (hr _ (by simp)) ha.2⟩
  · left; right
    exact ⟨small_le rev (hr _ (by simp)) ha.1,small_le rev (hr _ (by simp)) ha.2⟩
  · right
    exact ⟨small_le rev (hr _ (by simp)) ha.1,small_le rev (hr _ (by simp)) ha.2⟩

private def coversBoth (a b c d e f : ℤ) :=
  span (decide (a ≤ 0)) (decide (b ≤ 0)) (decide (c ≤ 0)) (decide (d ≤ 0))
    (decide (e ≤ 0)) (decide (f ≤ 0)) = true ∧
  span (!decide (a < 0)) (!decide (b < 0)) (!decide (c < 0)) (!decide (d < 0))
    (!decide (e < 0)) (!decide (f < 0)) = true

private theorem window (a b c d e f g h i j : List ℤ)
    (hr : Reduced [a,b,c,d,e,f,g,h,i,j]) (he : matrixPath [a,b,c,d,e,f,g,h,i,j] = 1) :
    coversBoth (mark (difference b d) c) (mark (difference c e) d) (mark (difference d f) e)
      (mark (difference e g) f) (mark (difference f h) g) (mark (difference g i) h) := by
  refine ⟨forward false _ _ _ _ _ _ _ _ _ _ hr he,?_⟩
  have hh : matrixPath (backwards [a,b,c,d,e,f,g,h,i,j]) = 1 := by
    rw [backwards_path,he,inv_one,mul_one,NormalizedReflectionFrame.swap_square]
  have hx := forward true j.reverse i.reverse h.reverse g.reverse f.reverse e.reverse d.reverse
    c.reverse b.reverse a.reverse (backwards_reduced hr) hh
  simp only [span,label,↓reduceIte,List.reverse_reverse,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    neg_nonpos,Bool.not_eq_true',decide_eq_false_iff_not,not_lt] at hx ⊢
  tauto

open Peak
open scoped Fin.NatCast

private def marked (l : List (List ℤ)) [NeZero l.length] (i : Fin l.length) :=
  mark (delta l i) (l.get (i+1))

private theorem signs (l : List (List ℤ)) [NeZero l.length] (hr : Reduced l)
    (he : matrixPath l = 1) :
    2 < (starts fun i => decide (marked l i ≤ 0)).card ∧
    2 < (starts fun i => decide (marked l i < 0)).card := by
  have hh (i : Fin l.length) : marked l i = delta l i ∨ delta l i = 0 := by
    by_cases h : delta l i = 0
    · exact Or.inr h
    · exact Or.inl (ite_eq_right h)
  constructor <;> apply three_runs l 0 hr he (zero_allowed l hr) <;> intro i <;>
    have h := hh i <;> unfold delta at h <;>
    simp only [left,right,Pi.zero_apply,zero_add,Int.cast_le] <;>
    split <;> rename_i ha <;> simp at ha <;> omega

private theorem rotate (a b c d e f g h i j : List ℤ)
    (hr : Reduced [a,b,c,d,e,f,g,h,i,j]) (he : matrixPath [a,b,c,d,e,f,g,h,i,j] = 1) :
    Reduced [b,c,d,e,f,g,h,i,j,a] ∧ matrixPath [b,c,d,e,f,g,h,i,j,a] = 1 := by
  let l := [b,c,d,e,f,g,h,i,j]
  change Reduced (l++[a]) ∧ matrixPath (l++[a]) = 1
  change Reduced ([a]++l) at hr
  change matrixPath ([a]++l) = 1 at he
  refine ⟨fun w hw => hr _ (by simpa [or_comm] using hw),?_⟩
  simp only [matrixPath,List.map_append,List.prod_append] at he ⊢
  exact mul_eq_one_comm.mp he

private theorem wrap8 : (8 : Fin 10)+1+1 = 0 := by decide
private theorem wrap : (9 : Fin 10)+1 = 0 := by decide
private theorem wrap9 : (9 : Fin 10)+1+1 = 1 := by decide

private theorem cycle (a b c d e f g h i j : List ℤ)
    (hr : Reduced [a,b,c,d,e,f,g,h,i,j]) (he : matrixPath [a,b,c,d,e,f,g,h,i,j] = 1) :
    let l := [a,b,c,d,e,f,g,h,i,j]
    letI : NeZero l.length := ⟨by simp [l]⟩
    ∃ i j : Fin l.length, i ≠ j ∧ marked l i = 0 ∧ marked l j = 0 := by
  intro l
  let : NeZero l.length := ⟨by simp [l]⟩
  have ht := signs l hr he
  have r0 := And.intro hr he
  have r1 := rotate _ _ _ _ _ _ _ _ _ _ r0.1 r0.2
  have r2 := rotate _ _ _ _ _ _ _ _ _ _ r1.1 r1.2
  have r3 := rotate _ _ _ _ _ _ _ _ _ _ r2.1 r2.2
  have r4 := rotate _ _ _ _ _ _ _ _ _ _ r3.1 r3.2
  have r5 := rotate _ _ _ _ _ _ _ _ _ _ r4.1 r4.2
  have r6 := rotate _ _ _ _ _ _ _ _ _ _ r5.1 r5.2
  have r7 := rotate _ _ _ _ _ _ _ _ _ _ r6.1 r6.2
  have r8 := rotate _ _ _ _ _ _ _ _ _ _ r7.1 r7.2
  have r9 := rotate _ _ _ _ _ _ _ _ _ _ r8.1 r8.2
  have w0 := window _ _ _ _ _ _ _ _ _ _ r9.1 r9.2
  have w1 := window _ _ _ _ _ _ _ _ _ _ r0.1 r0.2
  have w2 := window _ _ _ _ _ _ _ _ _ _ r1.1 r1.2
  have w3 := window _ _ _ _ _ _ _ _ _ _ r2.1 r2.2
  have w4 := window _ _ _ _ _ _ _ _ _ _ r3.1 r3.2
  have w5 := window _ _ _ _ _ _ _ _ _ _ r4.1 r4.2
  have w6 := window _ _ _ _ _ _ _ _ _ _ r5.1 r5.2
  have w7 := window _ _ _ _ _ _ _ _ _ _ r6.1 r6.2
  have w8 := window _ _ _ _ _ _ _ _ _ _ r7.1 r7.2
  have w9 := window _ _ _ _ _ _ _ _ _ _ r8.1 r8.2
  have d0 : marked l (0 : Fin 10) = mark (difference a c) b := rfl
  have d1 : marked l (1 : Fin 10) = mark (difference b d) c := rfl
  have d2 : marked l (2 : Fin 10) = mark (difference c e) d := rfl
  have d3 : marked l (3 : Fin 10) = mark (difference d f) e := rfl
  have d4 : marked l (4 : Fin 10) = mark (difference e g) f := rfl
  have d5 : marked l (5 : Fin 10) = mark (difference f h) g := rfl
  have d6 : marked l (6 : Fin 10) = mark (difference g i) h := rfl
  have d7 : marked l (7 : Fin 10) = mark (difference h j) i := rfl
  have d8 : marked l (8 : Fin 10) = mark (difference i a) j := by
    unfold marked delta
    rw [show (8 : Fin l.length)+1+1 = (0 : Fin l.length) from wrap8]
    rfl
  have d9 : marked l (9 : Fin 10) = mark (difference j b) a := by
    unfold marked delta
    rw [show (9 : Fin l.length)+1+1 = (1 : Fin l.length) from wrap9,
      show (9 : Fin l.length)+1 = (0 : Fin l.length) from wrap]
    rfl
  apply two_zeros (marked l) _ _ ht.1 ht.2
  all_goals
    simp only [Covered,covers,Bool.and_eq_true,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨w0.1,w1.1⟩,w2.1⟩,w3.1⟩,w4.1⟩,w5.1⟩,w6.1⟩,w7.1⟩,w8.1⟩,w9.1⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨w0.2,w1.2⟩,w2.2⟩,w3.2⟩,w4.2⟩,w5.2⟩,w6.2⟩,w7.2⟩,w8.2⟩,w9.2⟩

private theorem marked_ties (l : List (List ℤ)) [NeZero l.length] (hr : Reduced l)
    (hl : l.length = 10) (he : matrixPath l = 1) :
    ∃ i j, i ≠ j ∧ marked l i = 0 ∧ marked l j = 0 := by
  iterate 10
    obtain _|⟨a,l⟩ := l
    · simp at hl
  have hn : l = [] := by simpa using hl
  subst l
  exact cycle _ _ _ _ _ _ _ _ _ _ hr he

def singletonTie (l : List (List ℤ)) [NeZero l.length] (i : Fin l.length) :=
  delta l i = 0 ∧ (l.get (i+1)).length = 1

private theorem mark_zero (l : List (List ℤ)) [NeZero l.length] (i : Fin l.length)
    (h : marked l i = 0) : singletonTie l i := by
  unfold marked mark at h
  unfold singletonTie
  split_ifs at h <;> omega

/-- Two distinct positions must have a singleton middle segment
whose neighbors have matching last and first indices. -/
theorem decagon_ties (l : List (List ℤ)) [NeZero l.length] (hr : Reduced l)
    (hl : l.length = 10) (he : matrixPath l = 1) :
    ∃ i j, i ≠ j ∧ singletonTie l i ∧ singletonTie l j := by
  obtain ⟨i,j,h,hi,hj⟩ := marked_ties l hr hl he
  exact ⟨i,j,h,mark_zero _ _ hi,mark_zero _ _ hj⟩

end Burau4.TurnCollection.Interior

namespace Burau4.TurnCollection

/-- At the ten-turn boundary one may require two singleton ties. -/
theorem faithful_iff_decagon_ties :
    Faithful ↔ ∀ (l : List (List ℤ)) [NeZero l.length], Reduced l →
      admissible l = true → Windows.allSplits l = true → threeRuns l = true →
      (∀ a, Peak.feasible l a = true → 2 < (Peak.starts a).card) →
      Interior.allCuts l = true →
      (l.length = 10 → ∃ i j, i ≠ j ∧ Interior.singletonTie l i ∧ Interior.singletonTie l j) →
      matrixPath l ≠ 1 := by
  rw [faithful_iff_interior]
  refine ⟨fun h l _ hr ha hw ht hp hi _ => h l hr ha hw ht hp hi,?_⟩
  intro h l _ hr ha hw ht hp hi he
  exact h l hr ha hw ht hp hi (fun hl => Interior.decagon_ties l hr hl he) he

end Burau4.TurnCollection
