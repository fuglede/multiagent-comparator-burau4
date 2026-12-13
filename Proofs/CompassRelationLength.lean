import Proofs.CompassSignCount

/-! Two positive words of equal weight giving the same matrix
give a kernel spelling after cancelling the common initial color. -/
namespace Burau4.Compass.OpenSlot
open ReflectionWords NormalizedReflectionFrame TurnCollection
noncomputable section

private theorem inv_spelling (l : List Color) : spelling l.reverse = (spelling l)⁻¹ := by
  induction l with
  | nil => simp [spelling]
  | cons i l ih =>
    have e : (symbol i)⁻¹ = symbol i := (mul_eq_one_iff_eq_inv'.mp (symbol_mul_self i)).symm
    rw [List.reverse_cons]
    simp [spelling,e] at ih ⊢
    rw [ih]

private theorem chains {i : Color} {l r : List Bool}
    (hn : l ≠ [] ∧ r ≠ []) (hne : l ≠ r) (hf : finish i l = finish i r)
    (he : rep (spelling (route i l)) = rep (spelling (route i r))) :
    42 ≤ (route i l).tail.length + (route i r).tail.length := by
  have hs : spelling (route i l) ≠ spelling (route i r) := by
    intro h
    have hh := spelling_injective (List.isChain_append.mp (route_chain i l)).1
      (List.isChain_append.mp (route_chain i r)).1 h
    exact hne (route_inj (i := i) (by rw [hh,hf]))
  obtain ⟨d,l,rfl⟩ := List.exists_cons_of_ne_nil hn.1
  obtain ⟨e,r,rfl⟩ := List.exists_cons_of_ne_nil hn.2
  simp only [route,show ∀ u, spelling (i::u) = symbol i * spelling u from fun _ => rfl,
    map_mul,ne_eq,mul_right_inj] at he hs
  let L := route (next i d) l
  let R := route (next i e) r
  let T := L++R.reverse
  have ht : spelling T = spelling L * (spelling R)⁻¹ := by
    rw [← inv_spelling]; simp [T,spelling]
  have hc := spelling_counts T (by rw [ht,ne_eq,mul_inv_eq_one]; exact hs)
    (by rw [ht,map_mul,map_inv]; exact mul_inv_eq_one.mpr he)
  have hh : T.count none + T.count (some false) + T.count (some true) = T.length := by
    suffices ∀ t : List Color, t.count none + t.count (some false) + t.count (some true) = t.length from this T
    intro t
    induction t with
    | nil => simp
    | cons c t ih => rcases c with _|(_|_) <;> simp <;> omega
  have hl : 42 ≤ T.length := by
    rw [← hh]
    exact Nat.add_le_add (Nat.add_le_add (hc _) (hc _)) (hc _)
  simpa [T,L,R,route] using hl


theorem relation_length {l r : List Bool} (hn : l ≠ [] ∧ r ≠ []) (hne : l ≠ r)
    (hw : l.length + l.count true = r.length + r.count true) (h : pencil l = pencil r) :
    44 ≤ l.length + r.length := by
  have hl := weight none l
  have hr := weight none r
  have hi : finish none l = finish none r ∧ asc none l = asc none r := by
    revert hl hr
    generalize finish none l = i
    generalize finish none r = j
    intro hl hr
    rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> simp [index] at * <;> omega
  have he := transfer none l
  rw [h,← transfer none r,hi.1,hi.2] at he
  have hh := smul_right_injective M (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz)) he
  have hc := congrArg (fun Z => Z * (frame (finish none r)).adjugate) hh
  simp only [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one] at hc
  have hv := chains hn hne hi.1 (by
    rw [rep_spelling,rep_spelling]
    exact Units.ext (smul_right_injective M (frame_det _) hc))
  simp only [List.length_tail,route_length] at hv
  have := List.length_pos_iff.mpr hn.1
  have := List.length_pos_iff.mpr hn.2
  omega

theorem MinimalLine.nineteen {w : List Bool} (h : MinimalLine w) : 19 ≤ w.length := by
  obtain ⟨m,rfl⟩ := h.ends (le_trans (by decide) h.six)
  have he := relation_length (h := h.returns.slide) (by simp [cube])
    (by simp [cube,List.replicate_succ]) (by simp; omega)
  simp only [cube,List.length_append,List.length_replicate] at he
  omega

end
end Burau4.Compass.OpenSlot
