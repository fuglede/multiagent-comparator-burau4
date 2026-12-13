import Proofs.CompassSafe

/-! A necessary local pattern in each direction of an odd square. -/
namespace Burau4.Compass
noncomputable section

def Defect (l : List Bool) : Prop :=
  ∃ n m r, ¬ Safe n m ∧ (l++l) ~r (block n ++ block m ++ spells r)

private theorem repeat_rotated {α : Type} {l r : List α} (h : l ~r r) :
    (l++l) ~r (r++r) := by
  obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn]
  have he := List.isRotated_append (l := l.take n) (l' := l.drop n ++ l)
  have he' : l.take n ++ (l.drop n ++ l) = l++l := by rw [← List.append_assoc,List.take_append_drop]
  rw [he'] at he
  rwa [List.append_assoc (l.drop n),← List.append_assoc (l.take n),List.take_append_drop,← List.append_assoc]

theorem Defect.rot {l r : List Bool} (hr : l ~r r) (h : Defect r) : Defect l := by
  obtain ⟨n,m,k,hs,hk⟩ := h
  exact ⟨n,m,k,hs,(repeat_rotated hr).trans hk⟩

private theorem spells_append (l r : List ℕ) :
    spells (l++r) = spells l ++ spells r := List.flatMap_append

private theorem in_blocks {l : List ℕ} (a : (l++l).IsChain Safe → False) :
    Defect (spells l) := by
  change ¬ (l++l).IsChain Safe at a
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at a
  push Not at a
  obtain ⟨n,m,r,s,he,hn⟩ := a
  refine ⟨n,m,s++r,hn,?_⟩
  rw [← spells_append,he,spells_append]
  apply List.IsRotated.trans List.isRotated_append
  simp [spells,List.append_assoc]
  exact List.IsRotated.refl _

theorem defect_spells {l : List ℕ} (h : Square (spells l)) : Defect (spells l) := by
  by_cases he : ∃ n ∈ l, n % 3 ≠ 2
  · obtain ⟨n,hn,hm⟩ := he
    obtain ⟨r,s,rfl⟩ := List.append_of_mem hn
    have hr : spells (r ++ n::s) ~r spells ((n::s) ++ r) := by
      rw [spells_append,spells_append (n::s)]
      exact List.isRotated_append
    apply Defect.rot hr
    exact in_blocks (unsafe_double (h.rotate hr) (by simpa using hm))
  · push Not at he
    apply in_blocks
    intro hs
    cases l with
    | nil => have := h.nonempty; simp [spells] at this
    | cons n l =>
      have hh := he n (by simp)
      cases l with
      | nil =>
        have ht := (List.isChain_cons_cons.mp hs).1.1 hh
        omega
      | cons m l =>
        have ht := (List.isChain_cons_cons.mp hs).1.1 (he m (by simp))
        omega

theorem blocks_of_head (l : List Bool) : ∃ k, spells k = true :: l := by
  suffices hh : ∀ l : List Bool, ∃ n k, spells (n::k) = true::l by
    obtain ⟨n,k,h⟩ := hh l
    exact ⟨_,h⟩
  intro r
  induction r with
  | nil => exact ⟨0,[],rfl⟩
  | cons d r ih =>
    obtain ⟨n,k,hk⟩ := ih
    cases d with
    | true => exact ⟨0,n::k,congrArg (true :: ·) hk⟩
    | false =>
      refine ⟨n+1,k,?_⟩
      change true :: (List.replicate n false ++ spells k) = _ at hk
      exact congrArg (fun r => true :: false :: r) (List.cons.inj hk).2

private theorem defect_mem {l : List Bool} (h : Square l) (ht : true ∈ l) : Defect l := by
  obtain ⟨r,s,rfl⟩ := List.append_of_mem ht
  apply Defect.rot List.isRotated_append
  obtain ⟨b,hb⟩ := blocks_of_head (s ++ r)
  have he := h.rotate List.isRotated_append
  change Square (true :: (s ++ r)) at he
  rw [← hb] at he
  change Defect (true :: (s ++ r))
  exact hb ▸ defect_spells he


theorem Defect.has_false {l : List Bool} (h : Defect l) : false ∈ l := by
  obtain ⟨n,m,k,hs,hr⟩ := h
  have hn : n ≠ 0 := by intro e; subst n; apply hs; simp [Safe]
  have hm : false ∈ l++l := by
    apply hr.perm.mem_iff.mpr
    simp [block,hn]
  simpa using hm

theorem Square.defect {l : List Bool} (h : Square l) : Defect l := by
  apply defect_mem h
  by_contra ht
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (List.ne_nil_of_length_pos h.nonempty)
  have he : x = false := by cases x <;> first | rfl | contradiction
  subst x
  have hm : true ∈ back l := List.mem_map.mpr ⟨false,by simpa using hx,rfl⟩
  have hh := (defect_mem h.backwards hm).has_false
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hh
  cases x
  · contradiction
  · exact ht (by simpa using hx)

theorem Square.both {l : List Bool} (h : Square l) : Defect l ∧ Defect (back l) :=
  ⟨h.defect,h.backwards.defect⟩

end
end Burau4.Compass
