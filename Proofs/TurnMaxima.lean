import Proofs.TurnLinks

/-! A maximum principle with no Lipschitz restrictions on the offsets.
A strict maximum of the bounds in a four-term row kills the leading
coefficient there. Priorities break ties and also compare the ends
of a bridge. -/
namespace Burau4.TurnCollection.Four
open Interior

private theorem top_add {r t : Window} {m : ℤ} (h : max r.n t.n ≤ m) :
    (r.add t).read m = r.read m + t.read m := by
  rcases h.eq_or_lt with he|hl
  · subst m
    simp [Window.read,Window.add]
  simp only [Window.read,Window.add]
  split_ifs <;> omega

private theorem top_row {a b : List ℤ} {r s t u : Window} (h : row a b r s t u) :
    let R := byC b r
    let S := byC b (byE a s)
    let T := byC a (byE b t)
    let U := byC a u
    let m := max (max R.n T.n) (max S.n U.n)
    R.read m + T.read m = S.read m + U.read m := by
  exact (top_add (le_max_left _ _)).symm.trans (h.1.trans (top_add (le_max_right _ _)))

def first (n p : ℤ) (x y z a b c : ℤ) : Bool :=
  decide ((x < n ∨ (x = n ∧ p < a)) ∧ (y < n ∨ (y = n ∧ p < b)) ∧
    (z < n ∨ (z = n ∧ p < c)))

private theorem vanish {r s t u : Window} {p a b c : ℤ}
    (h : let m := max (max r.n t.n) (max s.n u.n)
         r.read m + t.read m = s.read m + u.read m)
    (hs : s.a ≠ 0 → a ≤ p) (ht : t.a ≠ 0 → b ≤ p) (hu : u.a ≠ 0 → c ≤ p)
    (hf : first r.n p s.n t.n u.n a b c = true) : r.a = 0 := by
  obtain ⟨x,y,z⟩ := of_decide_eq_true hf
  have off (w : Window) (q : ℤ) (hw : w.a ≠ 0 → q ≤ p)
      (hd : w.n < r.n ∨ (w.n = r.n ∧ p < q)) : w.read r.n = 0 := by
    unfold Window.read
    split_ifs <;> omega
  have eq : max (max r.n t.n) (max s.n u.n) = r.n := by omega
  dsimp only at h
  rw [eq,off s a hs x,off t b ht y,off u c hu z] at h
  simpa [Window.read] using h

private theorem unique {a b : List ℤ} {r s t u : Window} {p q v w : ℤ}
    (h : row a b r s t u) :
    let d := bounds a b r.n s.n t.n u.n
    (r.a ≠ 0 → (s.a ≠ 0 → q ≤ p) → (t.a ≠ 0 → v ≤ p) → (u.a ≠ 0 → w ≤ p) →
      first d.r p d.s d.t d.u q v w = false) ∧
    (s.a ≠ 0 → (r.a ≠ 0 → p ≤ q) → (t.a ≠ 0 → v ≤ q) → (u.a ≠ 0 → w ≤ q) →
      first d.s q d.r d.t d.u p v w = false) ∧
    (t.a ≠ 0 → (r.a ≠ 0 → p ≤ v) → (s.a ≠ 0 → q ≤ v) → (u.a ≠ 0 → w ≤ v) →
      first d.t v d.r d.s d.u p q w = false) ∧
    (u.a ≠ 0 → (r.a ≠ 0 → p ≤ w) → (s.a ≠ 0 → q ≤ w) → (t.a ≠ 0 → v ≤ w) →
      first d.u w d.r d.s d.t p q v = false) := by
  let R := byC b r
  let S := byC b (byE a s)
  let T := byC a (byE b t)
  let U := byC a u
  have e := top_row h
  change R.read _ + T.read _ = S.read _ + U.read _ at e
  have hr : R.a ≠ 0 ↔ r.a ≠ 0 := by simp [R,byC,shift,sgn_ne]
  have hs : S.a ≠ 0 ↔ s.a ≠ 0 := by simp [S,byC,byE,shift,sgn_ne]
  have ht : T.a ≠ 0 ↔ t.a ≠ 0 := by simp [T,byC,byE,shift,sgn_ne]
  have hu : U.a ≠ 0 ↔ u.a ≠ 0 := by simp [U,byC,shift,sgn_ne]
  dsimp only
  simp only [← hr,← hs,← ht,← hu]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro hn h₁ h₂ h₃
    apply Bool.eq_false_iff.mpr
    intro hf
    apply hn
  · exact vanish (r := R) (s := S) (t := T) (u := U) e h₁ h₂ h₃ hf
  · apply vanish (r := S) (s := R) (t := U) (u := T) _ h₁ h₃ h₂
    · have h := of_decide_eq_true hf
      exact decide_eq_true ⟨h.1,h.2.2,h.2.1⟩
    · dsimp only; rw [max_comm (max S.n U.n)]; exact e.symm
  · apply vanish (r := T) (s := S) (t := R) (u := U) _ h₂ h₁ h₃
    · have h := of_decide_eq_true hf
      exact decide_eq_true ⟨h.2.1,h.1,h.2.2⟩
    · dsimp only; rw [max_comm T.n R.n,add_comm (T.read _)]; exact e
  · apply vanish (r := U) (s := R) (t := S) (u := T) _ h₁ h₂ h₃ hf
    dsimp only
    rw [max_comm U.n S.n,max_comm (max S.n U.n),add_comm (U.read _)]; exact e.symm

variable (l : List (List ℤ)) [NeZero l.length] (p r : Fin l.length → ℤ)

def choices (i : Fin l.length) : Bool × Bool × Bool × Bool :=
  let d := atCut l p i
  let x := r (i-1)
  let y := r i
  let z := r (i+1)
  let w := r (i+1+1)
  (first d.r x d.s d.t d.u y z w,first d.s y d.r d.t d.u x z w,
   first d.t z d.r d.s d.u x y w,first d.u w d.r d.s d.t x y z)

def possible (i : Fin l.length) : Bool :=
  let f := choices l p r
  decide ((f (i+1)).1 = false ∧ (f i).2.1 = false ∧ (f (i-1)).2.2.1 = false ∧
    (f (i-1-1)).2.2.2 = false ∧
    (linked l p i = true → r (i+1) ≤ r i) ∧ (linked l p (i-1) = true → r (i-1) ≤ r i) ∧
    (bridge l p (i+1+1) = true → r (i+1+1+1+1+1) ≤ r i) ∧
    (bridge l p (i-1-1-1) = true → r (i-1-1-1-1-1) ≤ r i))

def candidates := Finset.univ.filter fun i => possible l p r i = true

private theorem peak (A B : Fin l.length → ℤ)
    (h : ∀ i, let v := fun q => (⟨p q,A q,B q⟩ : Window)
              row (l.get i) (l.get (i+1+1)).reverse
                (v (i-1)) (v i) (v (i+1)) (v (i+1+1)))
    (i : Fin l.length) (ha : A i ≠ 0) (hm : ∀ j, A j ≠ 0 → r j ≤ r i) :
    i ∈ candidates l p r := by
  have hh (j) := unique (p := r (j-1)) (q := r j) (v := r (j+1)) (w := r (j+1+1)) (h j)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true ?_⟩
  simp only [choices,atCut,sub_add_cancel,add_sub_cancel_right]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hx := (hh (i+1)).1
    simp only [add_sub_cancel_right] at hx
    exact hx ha (hm _) (hm _) (hm _)
  · exact (hh i).2.1 ha (hm _) (hm _) (hm _)
  · have hx := (hh (i-1)).2.2.1
    simp only [sub_add_cancel] at hx
    exact hx ha (hm _) (hm _) (hm _)
  · have hx := (hh (i-1-1)).2.2.2
    simp only [sub_add_cancel] at hx
    exact hx ha (hm _) (hm _) (hm _)
  · intro hl
    exact hm _ (by rwa [← transmit l p A B h i hl])
  · intro hl
    apply hm
    simpa only [transmit l p A B h (i-1) hl,sub_add_cancel] using ha
  · intro hb
    have e := across l p A B h _ hb
    simp only [add_sub_cancel_right] at e
    exact hm _ (by rwa [← e])
  · intro hb
    have e := across l p A B h _ hb
    simp only [sub_add_cancel] at e
    exact hm _ (by rwa [e])

/-- No restriction on offsets or priorities. -/
theorem three_candidates (hr : Reduced l) (he : matrixPath l = 1) :
    2 < (candidates l p r).card := by
  have more (j k : Fin l.length) : ∃ i ∈ candidates l p r, j ≠ i ∧ k ≠ i := by
    obtain ⟨A,B,⟨a,ha⟩,hj,_,hk,_,h⟩ := compatible l hr he p j k
    let s := Finset.univ.filter fun i => A i ≠ 0
    obtain ⟨i,hi,hm⟩ := s.exists_max_image r ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    have hn := (Finset.mem_filter.mp hi).2
    exact ⟨i,peak l p r A B h i hn (fun t ht =>
      hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)),fun e => hn (e ▸ hj),fun e => hn (e ▸ hk)⟩
  obtain ⟨i,hi,_⟩ := more 0 0
  obtain ⟨j,hj,hij,_⟩ := more i i
  obtain ⟨k,hk,hik,hjk⟩ := more i j
  exact Finset.two_lt_card.mpr ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩

end Burau4.TurnCollection.Four
