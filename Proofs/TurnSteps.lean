import Proofs.TurnInterior

/-! Translate spacing into statements about the indices alone.
When all differences across a segment have absolute value one, an
identity requires at least two short falls and two short rises. -/
namespace Burau4.TurnCollection.Interior

def shortFall : List ℤ → Bool
  | [i,j] => decide (j < i)
  | [i,j,k] => decide (j < i ∧ k < j)
  | _ => false

def difference (a c : List ℤ) := (profile a).j - (profile c).i

private def Bad (s : Site) :=
  (s.gap ≤ 0 ∧ ¬ Drop s) ∨ s.gap = 1 ∨ Bridge s

private theorem bad_site {l : List Site} (h : Close l) : ∃ s ∈ l, Bad s := by
  rcases h with ⟨p,q,s,t,rfl,h⟩|⟨p,q,s,t,u,rfl,_,_,ht⟩
  · have hs : s ∈ p ++ s::t::q := by simp
    have ht : t ∈ p ++ s::t::q := by simp
    rcases h with ⟨a,b,c⟩|⟨_,b⟩|⟨a,_⟩
    · by_cases d : Drop s
      · exact ⟨t,ht,Or.inl ⟨b,fun e => c ⟨d,e⟩⟩⟩
      · exact ⟨s,hs,Or.inl ⟨a,d⟩⟩
    · exact ⟨t,ht,Or.inr (Or.inl b)⟩
    · exact ⟨s,hs,Or.inr (Or.inl a)⟩
  · exact ⟨t,by simp,Or.inr (Or.inr ht)⟩

theorem length_le (b : List ℤ) : (b.length : ℤ) ≤ (profile b).L := by
  induction b with
  | nil => exact le_rfl
  | cons i l ih =>
    match l with
    | [] => exact le_rfl
    | j::l =>
      simp only [profile,List.length_cons,Nat.cast_succ] at *
      omega

private theorem classify {a b c : List ℤ} (hb : b ≠ []) (hc : b.IsChain (· ≠ ·))
    (h : Bad (site a b c)) :
    difference a c ≤ -2 ∨ difference a c = 0 ∨
      (difference a c = -1 ∧ shortFall b = true) := by
  have hn := length_le b
  simp only [Bad,Bridge,Drop,site,decide_eq_false_iff_not] at h
  unfold difference
  match b with
  | [] => contradiction
  | [i] =>
    simp [profile,sgn] at h
    omega
  | [i,j] =>
    simp [profile,sgn] at h
    simp [shortFall]
    simp at hc
    omega
  | [i,j,k] =>
    simp [profile] at h
    simp [shortFall]
    simp at hc
    omega
  | i::j::k::m::l =>
    simp only [List.length_cons,Nat.cast_succ] at hn
    omega

private theorem of_sites {l : List (List ℤ)} {s : Site} (h : s ∈ sites l) :
    ∃ p a b c q, l = p ++ a::b::c::q ∧ s = site a b c := by
  induction l with
  | nil => simp [sites] at h
  | cons a l ih =>
    match l with
    | [] | [_] => simp [sites] at h
    | b::c::l =>
      rw [sites] at h
      rcases List.mem_cons.mp h with he|h
      · exact ⟨[],a,b,c,l,rfl,he⟩
      obtain ⟨p,d,e,f,q,hl,hs⟩ := ih h
      exact ⟨a::p,d,e,f,q,by rw [hl]; rfl,hs⟩

/-- Every cut forces a repeat, a rise of at least two across a
segment, or a rise of one across a short strictly decreasing segment. -/
theorem index_witness {l : List (List ℤ)} (hr : Reduced l) (hl : 4 ≤ l.length)
    (he : matrixPath l = 1) :
    ∃ p a b c q, l.dropLast.tail = p ++ a::b::c::q ∧
      (difference a c ≤ -2 ∨ difference a c = 0 ∨
        (difference a c = -1 ∧ shortFall b = true)) := by
  obtain ⟨s,hs,h⟩ := bad_site (necessary hr hl he).2.2
  obtain ⟨p,a,b,c,q,he,rfl⟩ := of_sites hs
  obtain ⟨hb,hc⟩ := hr b (List.mem_of_mem_dropLast (List.mem_of_mem_tail (by rw [he]; simp)))
  exact ⟨p,a,b,c,q,he,classify hb hc h⟩

/-- Every last index and the first index two segments later
differ by one, including comparisons across the seam. -/
def UnitSteps (l : List (List ℤ)) : Prop :=
  ∀ p q u a b c v, l = p++q → q++p = u ++ a::b::c::v →
    difference a c = -1 ∨ difference a c = 1

private theorem ends (a : List ℤ) :
    (profile a).i = a.head?.getD 0 ∧ (profile a).j = a.getLast?.getD 0 := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    match l with
    | [] => exact ⟨rfl,rfl⟩
    | j::l => exact ⟨rfl,ih.2⟩

theorem back_diff (a c : List ℤ) :
    difference c.reverse a.reverse = -difference a c := by
  simp only [difference,(ends c.reverse).2,(ends a.reverse).1,(ends a).2,(ends c).1,
    List.getLast?_reverse,List.head?_reverse,neg_sub]

private theorem back_append (p q : List (List ℤ)) :
    backwards (p++q) = backwards q ++ backwards p := by simp [backwards]

theorem UnitSteps.back {l : List (List ℤ)} (h : UnitSteps l) : UnitSteps (backwards l) := by
  intro p q u a b c v hp hq
  have he : l = backwards q ++ backwards p := by
    rw [← back_append,← hp]
    simp [backwards,List.map_reverse]
  have hr : backwards p ++ backwards q =
      backwards v ++ c.reverse::b.reverse::a.reverse::backwards u := by
    rw [← back_append,hq,back_append]
    simp [backwards]
  have hh := h _ _ _ _ _ _ _ he hr
  rw [back_diff] at hh
  omega

private theorem insert_ends {l p q : List (List ℤ)} {a b c : List ℤ}
    (h : l.dropLast.tail = p ++ a::b::c::q) :
    ∃ d v, l = d :: (p ++ a::b::c::v) := by
  cases l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l e =>
    rw [List.dropLast_concat] at h
    cases l with
    | nil => simp at h
    | cons d l =>
      change l = _ at h
      exact ⟨d,q++[e],by simp [h]⟩

private theorem rotated_fall {l : List (List ℤ)} (hr : Reduced l) (hl : 4 ≤ l.length)
    (he : matrixPath l = 1) (hs : UnitSteps l) (p q : List (List ℤ)) (hp : l = p++q) :
    0 < (q++p).tail.countP shortFall := by
  subst l
  have hr' : Reduced (q++p) := fun w hw => hr _ (by simpa [or_comm] using hw)
  have he' : matrixPath (q++p) = 1 := by
    simp only [matrixPath,List.map_append,List.prod_append] at he ⊢
    exact mul_eq_one_comm.mp he
  obtain ⟨u,a,b,c,v,hu,hd⟩ := index_witness hr' (by simpa [Nat.add_comm] using hl) he'
  obtain ⟨d,w,hw⟩ := insert_ends hu
  have hu := hs p q (d::u) a b c w rfl hw
  have hb : shortFall b = true := by rcases hd with h|h|h <;> first | omega | exact h.2
  exact List.countP_pos_iff.mpr ⟨b,by simp [hw],hb⟩

theorem two_falls {l : List (List ℤ)} (hr : Reduced l) (hl : 4 ≤ l.length)
    (he : matrixPath l = 1) (hs : UnitSteps l) : 2 ≤ l.countP shortFall := by
  have h := rotated_fall hr hl he hs [] l rfl
  rw [List.append_nil] at h
  obtain ⟨w,hw,hf⟩ := List.countP_pos_iff.mp h
  obtain ⟨p,q,hp⟩ := List.append_of_mem (List.mem_of_mem_tail hw)
  have hh := rotated_fall hr hl he hs _ _ hp
  simp only [List.cons_append,List.tail_cons,List.countP_append] at hh
  rw [hp,List.countP_append,List.countP_cons,ite_eq_left hf]
  omega

theorem short_segments {l : List (List ℤ)} (hr : Reduced l) (hl : 4 ≤ l.length)
    (he : matrixPath l = 1) (hs : UnitSteps l) :
    2 ≤ l.countP shortFall ∧ 2 ≤ l.countP (shortFall ∘ List.reverse) := by
  have hb : matrixPath (backwards l) = 1 := by
    rw [backwards_path,he,inv_one,mul_one,NormalizedReflectionFrame.swap_square]
  exact ⟨two_falls hr hl he hs,by
    simpa only [backwards,List.countP_map,List.countP_reverse] using
      two_falls (backwards_reduced hr) (by simpa [backwards] using hl) hb hs.back⟩

end Burau4.TurnCollection.Interior
