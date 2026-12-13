import Proofs.CompassSplitLex

/-! The same lexicographic maximum favors moving Q's to the right.
Retracing reverses the order of the slots and exchanges the letters. -/
namespace Burau4.Compass
noncomputable section

private theorem flip_lt {l r : List Bool} (he : l.length = r.length) (h : l < r) :
    flip r < flip l := by
  induction l generalizing r with
  | nil =>
    have hr : r = [] := List.eq_nil_of_length_eq_zero he.symm
    subst r
    exact (lt_irrefl _ h).elim
  | cons d l ih =>
    cases r with
    | nil => simp at he
    | cons e r =>
      have hh := (List.lt_iff_lex_lt _ _).mp h
      cases hh with
      | rel hlt =>
        exact List.Lex.rel (show (!e) < (!d) by cases d <;> cases e <;> first | decide | contradiction)
      | cons htail => exact List.Lex.cons (ih (by simpa using he) htail)

theorem back_involution (l : List Bool) : back (back l) = l := by
  simp [back,List.map_reverse,Function.comp_def]

theorem back_move (p l r : List Bool) {i j a b : ℕ}
    (hl : false ∈ l) (ha : i < a) (he : i+j = a+b) :
    back (p ++ splitWord l r i j) < back (p ++ splitWord l r a b) := by
  apply flip_lt (by simp only [List.length_reverse]; exact (move_counts p l r he).1.symm)
  have he' (x y : ℕ) : (p ++ splitWord l r x y).reverse =
      r.reverse ++ splitWord l.reverse p.reverse y x := by
    simp [splitWord,extra]
  rw [he',he']
  exact lex_move _ _ _ (by simpa) (by omega)

theorem Square.larger_back {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    (hs : ¬ AllSplits (back w)) :
    ∃ z, w < z ∧ w.length = z.length ∧ w.count false = z.count false ∧ Square z := by
  have hw := h.backwards
  have hy : (back w).length % 2 = 1 := by simpa [back] using ho
  have hx := back_involution w
  unfold AllSplits at hs
  push Not at hs
  obtain ⟨p,l,r,i,j,hl,hk,hp⟩ := hs
  rw [hk] at hw hy hx
  have hr := split_rotate p l r i j
  obtain ⟨a,b,ha,he,hg⟩ := ((hw.rotate hr).preferred_or_larger
    (by rwa [← hr.perm.length_eq])).resolve_left hp
  rw [← hx]
  have hm := move_counts p l r he
  refine ⟨_,back_move _ _ _ hl ha he,by simpa [back] using hm.1,?_,
    (hg.rotate (split_rotate p l r a b).symm).backwards⟩
  have eq (s : List Bool) : (back s).count false + s.count false = s.length := by
    have := count_back s
    have := counts s
    have := counts (back s)
    have hlen : (back s).length = s.length := by simp [back]
    omega
  have := eq (p ++ splitWord l r i j)
  have := eq (p ++ splitWord l r a b)
  omega

end
end Burau4.Compass
