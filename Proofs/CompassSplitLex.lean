import Proofs.CompassSplitChoice

/-! The preferred-split rule can be imposed simultaneously on all pairs
of distinct P runs, by choosing a lexicographic maximum. -/
namespace Burau4.Compass
noncomputable section

def AllSplits (w : List Bool) : Prop :=
  ∀ p l r i j, false ∈ l → w = p ++ splitWord l r i j → Preferred l (r++p) i j

private theorem lex_more {l : List Bool} (hl : false ∈ l)
    (u v : List Bool) {n : ℕ} (hn : 0 < n) :
    l ++ u < List.replicate n true ++ (l ++ v) := by
  induction l with
  | nil => simp at hl
  | cons d l ih =>
    cases d
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [List.replicate_succ,List.cons_append,List.cons_append]
      exact List.Lex.rel (by decide : false < true)
    · rw [show List.replicate n true ++ (true::l ++ v) =
          true::(List.replicate n true ++ (l++v)) by
            rw [List.cons_append,← List.singleton_append,← List.append_assoc,
              show [true] = List.replicate 1 true from rfl,List.replicate_append_replicate,
              List.replicate_succ,List.cons_append],List.cons_append]
      exact List.Lex.cons (ih (by simpa using hl))

private theorem lex_prefix (p : List Bool) {l r : List Bool} (h : l < r) : p++l < p++r := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact List.Lex.cons ih

theorem lex_move (p l r : List Bool) {i j a b : ℕ} (hl : false ∈ l) (ha : i < a) :
    p ++ splitWord l r i j < p ++ splitWord l r a b := by
  apply lex_prefix
  have he : extra a = extra i ++ extra (a-i) := by
    rw [extra,extra,extra,List.replicate_append_replicate]
    congr 1
    omega
  rw [splitWord,splitWord,he,List.append_assoc]
  exact lex_prefix _ (lex_more hl _ _ (by omega))

theorem split_rotate (p l r : List Bool) (i j : ℕ) :
    p ++ splitWord l r i j ~r splitWord l (r++p) i j := by
  apply List.IsRotated.trans List.isRotated_append
  simp only [splitWord,List.append_assoc]
  exact List.IsRotated.refl _

theorem move_counts (p l r : List Bool) {i j a b : ℕ} (he : i+j = a+b) :
    (p ++ splitWord l r i j).length = (p ++ splitWord l r a b).length ∧
    (p ++ splitWord l r i j).count false = (p ++ splitWord l r a b).count false := by
  simp [splitWord,extra,List.count_replicate]
  omega

theorem Square.larger {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    (hs : ¬ AllSplits w) :
    ∃ z, w < z ∧ w.length = z.length ∧ w.count false = z.count false ∧ Square z := by
  unfold AllSplits at hs
  push Not at hs
  obtain ⟨p,l,r,i,j,hl,rfl,hp⟩ := hs
  have hr := split_rotate p l r i j
  obtain ⟨a,b,ha,he,hg⟩ := ((h.rotate hr).preferred_or_larger
    (by rwa [← hr.perm.length_eq])).resolve_left hp
  have hm := move_counts p l r he
  exact ⟨_,lex_move p l r hl ha,hm.1,hm.2,hg.rotate (split_rotate p l r a b).symm⟩

end
end Burau4.Compass
