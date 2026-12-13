import Proofs.CompassChanges

/-! The plane obstruction guarantees a conflict. Hence at least
five runs of each direction are needed, whatever their lengths. -/
namespace Burau4.Compass
noncomputable section

theorem rotate_double (w : List Bool) (n : ℕ) :
    (w++w).rotate n = w.rotate n ++ w.rotate n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp
    | cons d w =>
      rw [List.cons_append,List.rotate_cons_succ,List.rotate_cons_succ,← ih]
      simp

theorem Defect.singleton {w : List Bool} (hd : Defect w) (hl : 3 ≤ w.length) :
    ∃ r, w ~r false::true::false::r := by
  obtain ⟨n,m,k,hs,hr⟩ := hd
  have hn : n ≠ 0 := by intro e; subst n; apply hs; simp [Safe]
  have hm : m ≠ 0 := by intro e; subst m; apply hs; simp [Safe]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  let x := true :: List.replicate n false
  let y := false :: true :: false :: (List.replicate m false ++ spells k)
  have he : w++w ~r x++y := by
    simpa [x,y,block,List.replicate_succ' (n := n),List.replicate_succ (n := m)] using hr
  obtain ⟨a,ha⟩ := he.trans List.isRotated_append
  rw [rotate_double] at ha
  have ht : w ~r w.rotate a := ⟨_,rfl⟩
  rw [← List.length_rotate w a] at hl
  generalize w.rotate a = t at ht ha hl
  rcases t with _|⟨d,_|⟨e,_|⟨f,r⟩⟩⟩ <;> simp at hl
  simp [y] at ha
  exact ⟨r,by simpa [ha.1,ha.2.1,ha.2.2.1] using ht⟩

theorem Square.ten_changes {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    10 ≤ changes w := by
  obtain ⟨r,hr⟩ := h.defect.singleton (odd_length h ho)
  have hs := h.rotate hr
  have hi : (false::true::false::r).length % 2 = 1 := hr.perm.length_eq ▸ ho
  have he : matched (false::true::false::r) < changes (false::true::false::r) :=
    conflict _ _ r (cyclic_ready hs hi)
  have := hs.eight_pairs hi
  have := changes_even (false::true::false::r)
  rw [changes_rotate hr]
  omega

end
end Burau4.Compass
