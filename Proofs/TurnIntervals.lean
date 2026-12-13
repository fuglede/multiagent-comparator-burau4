import Proofs.TurnHeight

/-! Exact elimination of the two unbounded starting slopes in the degree
test. From the third turn onwards only a finite interval is needed. -/
namespace Burau4.TurnCollection

private abbrev idx (r : Bool) (w : List ℤ) := oriented r (profile w)
private def cap (a b : Profile) := b.i - (a.H - a.i + a.j)

/-- Empty intervals have lower endpoint greater than upper endpoint.
At a tie the input j is forbidden, so lo = j costs one at the top. -/
def update (j k : ℤ) (I : ℤ × ℤ) : ℤ × ℤ :=
  if I.2 < I.1 then I else
    (k - max (I.2-j) 0, k - (if I.1 = j then 1 else max (I.1-j) 0))

def Inside (I : ℤ × ℤ) (x : ℤ) := I.1 ≤ x ∧ x ≤ I.2

private theorem update_iff (j k : ℤ) (I : ℤ × ℤ) (x : ℤ) :
    Inside (update j k I) x ↔
      ∃ y, Inside I y ∧ y ≠ j ∧ x = k - max (y-j) 0 := by
  unfold Inside update
  constructor
  · intro h
    split_ifs at h <;> by_cases he : x = k
    all_goals try omega
    all_goals first | exact ⟨I.1,by omega⟩ | exact ⟨k-x+j,by omega⟩
  · rintro ⟨y,hy,hne,rfl⟩
    split_ifs <;> omega

/-- The non-tied outputs of the first three turns fill an interval.
Each further turn transforms that interval exactly. -/
def reach (r : Bool) (a b c : List ℤ) : List (List ℤ) → ℤ × ℤ
  | [] =>
    let k := cap (idx r a) (idx r b)
    (k - max (cap (idx r b) (idx r c) - (idx r a).j) 0, k)
  | d::l =>
    update (idx r a).j (cap (idx r a) (idx r b)) (reach r b c d l)

private def Hit (r : Bool) (l : List (List ℤ)) (x y : ℤ) :=
  ∃ s, scan r l s = some (x,y)

private theorem hit_one (r : Bool) (a : List ℤ) (x y : ℤ) :
    Hit r [a] x y ↔ y = (idx r a).i := by
  let p := idx r a
  change (∃ s, step p s = some (x,y)) ↔ y = p.i
  constructor
  · rintro ⟨s,h⟩
    simp [step,ite_eq_iff] at h
    exact h.2.2.symm
  · intro h
    refine ⟨(p.j-1,x+(p.H-p.i+p.j)),?_⟩
    simp [step,h]

private theorem hit_step (r : Bool) (a b : List ℤ) (l : List (List ℤ)) (x y : ℤ)
    (h : ∀ u v, Hit r (b::l) u v → v = (idx r b).i) :
    Hit r (a::b::l) x y ↔ y = (idx r a).i ∧
      ∃ z, Hit r (b::l) z (idx r b).i ∧ z ≠ (idx r a).j ∧
        x = cap (idx r a) (idx r b) - max (z-(idx r a).j) 0 := by
  constructor
  · rintro ⟨s,hs⟩
    rw [scan,Option.bind_eq_some_iff] at hs
    obtain ⟨⟨u,v⟩,hu,hv⟩ := hs
    obtain rfl := h u v ⟨s,hu⟩
    change step (idx r a) _ = _ at hv
    simp [step,ite_eq_iff] at hv
    exact ⟨hv.2.2.symm,u,⟨s,hu⟩,hv.1,by unfold cap; omega⟩
  · rintro ⟨rfl,z,⟨s,hs⟩,hne,rfl⟩
    refine ⟨s,?_⟩
    rw [scan,hs,Option.bind_some]
    change step (idx r a) _ = _
    rw [step,ite_eq_right hne]
    congr 2
    unfold cap
    omega

private theorem hit_two (r : Bool) (a b : List ℤ) (x y : ℤ) :
    Hit r [a,b] x y ↔ y = (idx r a).i ∧ x ≤ cap (idx r a) (idx r b) := by
  rw [hit_step r a b [] x y (fun u v => (hit_one r b u v).mp)]
  simp only [hit_one, true_and]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,_,e⟩; omega
  · intro h
    by_cases he : x = cap (idx r a) (idx r b)
    · exact ⟨(idx r a).j-1,by omega⟩
    · exact ⟨(idx r a).j + cap (idx r a) (idx r b) - x,by omega⟩

theorem reach_spec (r : Bool) (a b c : List ℤ) (l : List (List ℤ)) (x y : ℤ) :
    (∃ s, scan r (a::b::c::l) s = some (x,y)) ↔
      y = (oriented r (profile a)).i ∧ Inside (reach r a b c l) x := by
  change Hit _ _ _ _ ↔ _
  induction l generalizing a b c x y with
  | nil =>
    rw [hit_step r a b [c] x y (fun u v h => ((hit_two r b c u v).mp h).1)]
    simp only [hit_two,true_and,reach,Inside]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨_,_,_,_⟩; omega
    · intro h
      by_cases he : x = cap (idx r a) (idx r b)
      · exact ⟨min (cap (idx r b) (idx r c)) ((idx r a).j-1),by omega⟩
      · exact ⟨(idx r a).j + cap (idx r a) (idx r b) - x,by omega⟩
  | cons d l ih =>
    rw [hit_step r a b (c::d::l) x y (fun u v h => ((ih b c d u v).mp h).1)]
    simp only [ih,reach,update_iff,idx,true_and]

def tied (r : Bool) : List (List ℤ) → Bool
  | a::b::c::l =>
    let I := reach r a b c l
    decide (I.2 < I.1)
  | _ => false

theorem tied_iff (r : Bool) (l : List (List ℤ)) :
    tied r l = true ↔ ∀ s, scan r l s = none := by
  have hn {l : List (List ℤ)} {x y : ℤ} (h : Hit r l x y) :
      ¬ ∀ s, scan r l s = none := by
    obtain ⟨s,e⟩ := h
    intro he
    rw [he] at e
    contradiction
  match l with
  | [] => simp [tied,scan]
  | [a] => exact iff_of_false (by simp [tied]) (hn ((hit_one r a 0 _).mpr rfl))
  | [a,b] => exact iff_of_false (by simp [tied]) (hn ((hit_two r a b _ _).mpr ⟨rfl,le_rfl⟩))
  | a::b::c::l =>
    rw [tied,decide_eq_true_eq]
    constructor
    · intro he s
      cases h : scan r (a::b::c::l) s with
      | none => rfl
      | some v =>
        obtain ⟨x,y⟩ := v
        have hh := ((reach_spec r a b c l x y).mp ⟨s,h⟩).2
        unfold Inside at hh
        omega
    · intro h
      by_contra! hle
      exact hn ((reach_spec r a b c l (reach r a b c l).1 _).mpr ⟨rfl,le_rfl,hle⟩) h

/-- All cyclic cuts and both Laurent ends. No slope search is needed. -/
def allTied (l : List (List ℤ)) : Bool :=
  (List.range (l.length+1)).all fun i =>
    let v := l.drop i ++ l.take i
    tied false v && tied true v

theorem allTied_iff (l : List (List ℤ)) : allTied l = true ↔ ForcedTies l := by
  simp only [allTied,List.all_eq_true,List.mem_range,Bool.and_eq_true,tied_iff]
  constructor
  · rintro h p q rfl r
    have e := h p.length (by simp)
    simp only [List.drop_left,List.take_left] at e
    cases r
    · exact e.1
    · exact e.2
  · intro h i _
    have e := h (l.take i) (l.drop i) (List.take_append_drop _ _).symm
    exact ⟨e false,e true⟩

/-- An executable necessary condition on normalized words. -/
def admissible (l : List (List ℤ)) : Bool :=
  decide (10 ≤ l.length) && decide (l.length % 2 = 0) &&
  decide (height l 0 = 0) && decide (height l 1 = 1) && allTied l

theorem faithful_iff_admissible :
    Faithful ↔ ∀ l, Reduced l → admissible l = true → matrixPath l ≠ 1 := by
  rw [faithful_iff_turns]
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,allTied_iff]
  constructor
  · rintro h l hr ⟨⟨⟨⟨hl,hp⟩,_⟩,_⟩,_⟩
    exact h l hr hl hp
  · intro h l hr hl hp he
    have hn : l ≠ [] := by intro e; simp [e] at hl
    exact h l hr ⟨⟨⟨⟨hl,hp⟩,height_eq he 0⟩,height_eq he 1⟩,forced_ties hr hn he⟩ he

end Burau4.TurnCollection
