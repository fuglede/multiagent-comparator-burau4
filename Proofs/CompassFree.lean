import Proofs.CompassReduction

/-! The two polynomial step matrices generate a free positive monoid
if and only if the four-strand representation is faithful. -/
namespace Burau4.Compass
open ReflectionWords NormalizedReflectionFrame TurnCollection
noncomputable section

theorem extended_injective (h : Faithful) : Function.Injective extendedFolded := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  obtain ⟨w,rfl,hw⟩ := extended_kernel hx
  have he : w = 1 := faithful_iff_free.mp h (hw.trans (map_one (rho.comp foldFree)).symm)
  change embed w = 1
  rw [he,map_one]

private theorem frame_cancel (i : Color) {A B : M}
    (h : A * frame i = B * frame i) : A = B := by
  have he := congrArg (fun Z => Z * (frame i).adjugate) h
  simp only [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one] at he
  exact smul_right_injective M (frame_det i) he

theorem route_inj {i : Color} {l r : List Bool}
    (h : route i l ++ [finish i l] = route i r ++ [finish i r]) : l = r := by
  induction l generalizing i r with
  | nil =>
    have he := congrArg List.length h
    simp [route_length] at he
    exact he.symm
  | cons d l ih =>
    cases r with
    | nil =>
      have he := congrArg List.length h
      simp [route_length] at he
    | cons e r =>
      simp only [route,finish,List.cons_append,List.cons.injEq,true_and] at h
      have hh := congrArg List.head? h
      have head (i : Color) (b : List Bool) :
          (route i b ++ [finish i b]).head? = some i := by cases b <;> rfl
      rw [head,head,Option.some.injEq] at hh
      have de : d = e := by
        rcases i with _|(_|_) <;> cases d <;> cases e <;> first | rfl | contradiction
      subst e
      exact congrArg (d :: ·) (ih h)

theorem weighted_eq (hf : Faithful) {l r : List Bool}
    (hw : l.length + l.count true = r.length + r.count true) (h : pencil l = pencil r) :
    l = r := by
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
  have heq : ReflectionWords.eval (route none l) = ReflectionWords.eval (route none r) :=
    Units.ext (frame_cancel _ (smul_right_injective M (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz)) he))
  have hs : spelling (route none l) = spelling (route none r) :=
    extended_injective hf ((rep_spelling _).trans (heq.trans (rep_spelling _).symm))
  have eq := spelling_injective (List.isChain_append.mp (route_chain none l)).1
    (List.isChain_append.mp (route_chain none r)).1 hs
  apply route_inj (i := none)
  rw [eq,hi.1]


theorem commute_iff (hf : Faithful) (l r : List Bool) :
    Commute (pencil l) (pencil r) ↔ l++r = r++l := by
  constructor
  · intro h
    apply weighted_eq hf
    · simp [Nat.add_comm]
    · rw [pencil_append,pencil_append,h.eq]
  · intro e
    change pencil l * pencil r = pencil r * pencil l
    rw [← pencil_append,← pencil_append,e]

private theorem markers {l r : List Bool} (h : ∀ d : Bool, l ++ d::r = r ++ d::l) :
    l = r := by
  have ht := h true
  have hf := h false
  rcases lt_trichotomy l.length r.length with hl|hl|hl
  · have hh := congrArg (fun b => b[l.length]?) ht
    have hg := congrArg (fun b => b[l.length]?) hf
    simp [List.getElem?_append,hl] at hh hg
    grind
  · exact List.append_inj_left ht hl
  · have hh := congrArg (fun b => b[r.length]?) ht
    have hg := congrArg (fun b => b[r.length]?) hf
    simp [List.getElem?_append,hl] at hh hg
    grind

theorem projective (hf : Faithful) {l r : List Bool} {a b : Polynomial ℤ}
    (ha : a ≠ 0) (h : a • pencil l = b • pencil r) : l = r := by
  apply markers
  intro d
  apply weighted_eq hf
  · simp [List.count_cons]; omega
  · apply smul_right_injective PM ha
    dsimp only
    rw [pencil_append,pencil_append,pencil_cons,pencil_cons,← smul_mul_assoc,h,
      smul_mul_assoc,← mul_smul_comm a,← mul_smul_comm a,
      h,mul_smul_comm,mul_smul_comm]


theorem faithful_iff_disjoint :
    Faithful ↔ ∀ l r, pencil (true :: l) ≠ pencil (false :: r) := by
  constructor
  · intro hf l r he
    have hh := projective (l := true::l) (r := false::r) hf (b := 1) one_ne_zero (by simpa using he)
    cases hh
  · intro h
    apply faithful_iff_binary.mpr
    intro l _ hn _ he
    cases l with
    | nil => simp at hn
    | cons d l =>
      let w := d::l
      have hw : pencil (w ++ w) = scalar (high w * 2) := by rw [pencil_append,← pow_two]; exact he
      have hh : pencil (w ++ w ++ [!d]) = pencil ((!d)::(w ++ w)) := by
        rw [pencil_append,hw,pencil_cons,pencil_cons,hw,show pencil [] = 1 from rfl,mul_one]
        simp [scalar]
      cases d
      · exact h (w++w) (l++w++[true]) hh.symm
      · exact h (l++w++[false]) (w++w) hh

theorem faithful_iff_free_monoid : Faithful ↔ Function.Injective pencil := by
  constructor
  · intro hf l r he
    exact projective hf (b := 1) one_ne_zero (by simpa using he)
  · intro h
    exact faithful_iff_disjoint.mpr fun _ _ he => by cases h he

theorem unfaithful_of_collision {l r : List Bool} (hd : l ≠ r) {a b : Polynomial ℤ}
    (ha : a ≠ 0) (h : a • pencil l = b • pencil r) :
    ∃ x : Braid, x ≠ 1 ∧ rho x = 1 := by
  by_contra hn
  push Not at hn
  have hf : Faithful := by
    apply (MonoidHom.ker_eq_bot_iff rho).mp
    apply bot_unique
    intro x hx
    change x = 1
    by_contra he
    exact hn x he hx
  exact hd (projective hf ha h)

end
end Burau4.Compass
